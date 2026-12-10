#include <stdlib.h>
#include <string.h>

#define MAXV 4000
#define MAXE 24000

static int head1[MAXV + 1], head2[MAXV + 1];
static int edges1[MAXE], edges2[MAXE];
static int order_arr[MAXV], comp_arr[MAXV];
static unsigned char vis[MAXV];
static int order_len;

static void dfs1(int v) {
    vis[v] = 1;
    for (int e = head1[v]; e < head1[v + 1]; e++) {
        int w = edges1[e];
        if (!vis[w]) dfs1(w);
    }
    order_arr[order_len++] = v;
}
static void dfs2(int v, int c) {
    comp_arr[v] = c;
    for (int e = head2[v]; e < head2[v + 1]; e++) {
        int w = edges2[e];
        if (comp_arr[w] < 0) dfs2(w, c);
    }
}

static const char *p, *endp;
static int next_int(void) {
    while (p < endp && (*p < '0' || *p > '9') && *p != '-') p++;
    int sign = 1;
    if (p < endp && *p == '-') { sign = -1; p++; }
    int x = 0;
    while (p < endp && *p >= '0' && *p <= '9') x = x * 10 + (*p++ - '0');
    return sign * x;
}
static inline int lit_id(int a) {
    return a > 0 ? 2 * (a - 1) : 2 * (-a - 1) + 1;
}

/* data: whole input file. out: answer bytes. Returns bytes written. */
long solve_all(const char *data, long len, char *out, long outcap) {
    p = data; endp = data + len;
    int T = next_int();
    char *o = out;
    static int deg[MAXV];
    for (int t = 0; t < T; t++) {
        int n = next_int();
        int m = next_int();
        int V = 2 * n, E = 2 * m;
        memset(deg, 0, sizeof(int) * V);
        /* first pass over clauses: count out-degrees; store clause pairs
           in edges1 temporarily (pairs), transpose counts in head2 area */
        static int ca[MAXE], cb[MAXE];
        for (int i = 0; i < m; i++) {
            int a = next_int(), b = next_int();
            int ia = lit_id(a), ib = lit_id(b);
            ca[i] = ia; cb[i] = ib;
            deg[ia ^ 1]++; deg[ib ^ 1]++;
        }
        head1[0] = 0;
        for (int v = 0; v < V; v++) head1[v + 1] = head1[v] + deg[v];
        static int fillp[MAXV];
        memcpy(fillp, head1, sizeof(int) * V);
        memset(deg, 0, sizeof(int) * V);
        for (int i = 0; i < m; i++) {
            int ia = ca[i], ib = cb[i];
            edges1[fillp[ia ^ 1]++] = ib; deg[ib]++;
            edges1[fillp[ib ^ 1]++] = ia; deg[ia]++;
        }
        head2[0] = 0;
        for (int v = 0; v < V; v++) head2[v + 1] = head2[v] + deg[v];
        memcpy(fillp, head2, sizeof(int) * V);
        for (int v = 0; v < V; v++)
            for (int e = head1[v]; e < head1[v + 1]; e++)
                edges2[fillp[edges1[e]]++] = v;
        (void)E;
        memset(vis, 0, V);
        order_len = 0;
        for (int v = 0; v < V; v++) if (!vis[v]) dfs1(v);
        for (int v = 0; v < V; v++) comp_arr[v] = -1;
        int c = 0;
        for (int i = order_len - 1; i >= 0; i--) {
            int v = order_arr[i];
            if (comp_arr[v] < 0) dfs2(v, c++);
        }
        int sat = 1;
        for (int i = 0; i < n; i++)
            if (comp_arr[2 * i] == comp_arr[2 * i + 1]) { sat = 0; break; }
        const char *s = sat ? "SAT\n" : "UNSAT\n";
        long sl = sat ? 4 : 6;
        if (o + sl <= out + outcap) { memcpy(o, s, sl); o += sl; }
    }
    return (long)(o - out);
}
