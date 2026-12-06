"""Fast 2-SAT solver v7 = v6 + Tarjan with negated-index finish marks.

When a node's SCC is assigned, its index is negated. The inner loop then
needs no separate on-stack array: index[w] > 0 means w is still open.
"""

import os
import sys


def _tarjan_literal(g, n):
    size = 2 * n + 1
    index = [0] * size
    low = [0] * size
    comp = [-1] * size
    stack = []
    counter = 1
    cid = 0
    for s in range(-n, n + 1):
        if s == 0 or index[s]:
            continue
        index[s] = low[s] = counter
        counter += 1
        stack.append(s)
        wv = [s]
        wi = [0]
        while wv:
            v = wv[-1]
            gv = g[v]
            i = wi[-1]
            descended = False
            lv = low[v]
            while i < len(gv):
                w = gv[i]
                i += 1
                iw = index[w]
                if iw == 0:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    wi[-1] = i
                    low[v] = lv
                    wv.append(w)
                    wi.append(0)
                    descended = True
                    break
                elif iw > 0 and iw < lv:
                    lv = iw
            if descended:
                continue
            low[v] = lv
            wv.pop()
            wi.pop()
            if wv:
                p = wv[-1]
                if lv < low[p]:
                    low[p] = lv
            if lv == index[v]:
                while True:
                    w = stack.pop()
                    comp[w] = cid
                    index[w] = -index[w]
                    if comp[-w] == cid:
                        return False
                    if w == v:
                        break
                cid += 1
    return True


def _tarjan_compact(g, k):
    nn = 2 * k
    index = [0] * nn
    low = [0] * nn
    comp = [-1] * nn
    stack = []
    counter = 1
    cid = 0
    for s in range(nn):
        if index[s]:
            continue
        index[s] = low[s] = counter
        counter += 1
        stack.append(s)
        wv = [s]
        wi = [0]
        while wv:
            v = wv[-1]
            gv = g[v]
            i = wi[-1]
            descended = False
            lv = low[v]
            while i < len(gv):
                w = gv[i]
                i += 1
                iw = index[w]
                if iw == 0:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    wi[-1] = i
                    low[v] = lv
                    wv.append(w)
                    wi.append(0)
                    descended = True
                    break
                elif iw > 0 and iw < lv:
                    lv = iw
            if descended:
                continue
            low[v] = lv
            wv.pop()
            wi.pop()
            if wv:
                p = wv[-1]
                if lv < low[p]:
                    low[p] = lv
            if lv == index[v]:
                while True:
                    w = stack.pop()
                    comp[w] = cid
                    index[w] = -index[w]
                    if comp[w ^ 1] == cid:
                        return False
                    if w == v:
                        break
                cid += 1
    return True


def satisfiable(ints, pos, n, m):
    end = pos + 2 * m
    if m >= n:
        g = [[] for _ in range(2 * n + 1)]
        i = pos
        while i < end:
            a = ints[i]
            b = ints[i + 1]
            i += 2
            if a == -b:
                continue
            g[-a].append(b)
            g[-b].append(a)
        return _tarjan_literal(g, n)

    used = bytearray(n + 1)
    i = pos
    while i < end:
        a = ints[i]
        b = ints[i + 1]
        i += 2
        used[a if a > 0 else -a] = 1
        used[b if b > 0 else -b] = 1
    cmap = [0] * (2 * n + 1)
    k = 0
    for v in range(1, n + 1):
        if used[v]:
            cmap[v] = 2 * k + 1
            cmap[-v] = 2 * k
            k += 1
    if k == 0:
        return True
    g = [[] for _ in range(2 * k)]
    i = pos
    while i < end:
        a = ints[i]
        b = ints[i + 1]
        i += 2
        if a == -b:
            continue
        ca = cmap[a]
        cb = cmap[b]
        g[ca ^ 1].append(cb)
        g[cb ^ 1].append(ca)
    return _tarjan_compact(g, k)


def solve_all(data):
    ints = list(map(int, data.split()))
    if not ints:
        return []
    t = ints[0]
    pos = 1
    out = []
    for _ in range(t):
        n = ints[pos]
        m = ints[pos + 1]
        pos += 2
        out.append("SAT" if satisfiable(ints, pos, n, m) else "UNSAT")
        pos += 2 * m
    return out


def main():
    if os.path.isdir("/input"):
        files = sorted(f for f in os.listdir("/input") if f.endswith(".in"))
        if files:
            os.makedirs("/output", exist_ok=True)
            for name in files:
                with open(os.path.join("/input", name), "rb") as fh:
                    res = solve_all(fh.read())
                out_name = name[:-3] + ".out"
                with open(os.path.join("/output", out_name), "w") as fh:
                    fh.write("\n".join(res))
                    if res:
                        fh.write("\n")
        return
    data = sys.stdin.buffer.read()
    if data.strip():
        res = solve_all(data)
        sys.stdout.write("\n".join(res) + "\n")


if __name__ == "__main__":
    main()
