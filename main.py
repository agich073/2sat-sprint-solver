"""Fast 2-SAT solver v15.

Parse is CPython's C JSON scanner (the _json accelerator used directly,
avoiding the json package's import cost) over a comma-translated buffer,
with a map(int, split()) fallback. The implication graph is walked with
Gabow's path-based SCC algorithm driven by edge popping: adjacency edges
are consumed as they are traversed, so no neighbour-index bookkeeping is
needed. One state array carries the walk: 0 is unvisited, a positive
value is the preorder while the vertex is active, and a negative value
is the finished component's id negated. When a component finishes,
still-unvisited negations of its members are marked finished with the
mirror component's id -- in a skew-symmetric graph the mirror of a
finished component is itself a component, and walking it could not
change the answer, so roughly half the graph is never walked. A
component closing over a literal and its negation ends the instance as
UNSAT at once. Sparse instances (m < n) are compacted to the variables
that appear before the walk.
"""

import os
import sys

_TT = {32: ",", 10: ",", 9: ",", 13: ","}


class _Ctx:
    pass


try:
    import _json

    _ctx = _Ctx()
    _ctx.object_hook = None
    _ctx.parse_float = float
    _ctx.parse_int = int
    _ctx.parse_constant = None
    _ctx.object_pairs_hook = None
    _ctx.memo = {}
    _ctx.strict = True
    _scan = _json.make_scanner(_ctx)
except Exception:
    _scan = None


def _parse_ints(data):
    if _scan is not None:
        try:
            return _scan("[" + data.decode().rstrip().translate(_TT) + "]", 0)[0]
        except Exception:
            pass
    return list(map(int, data.split()))


def _gabow_literal(g, n):
    size = 2 * n + 1
    state = [0] * size
    stack = []
    bounds = []
    counter = 1
    cid = 0
    for s in range(-n, n + 1):
        if s == 0 or state[s] or not g[s]:
            continue
        state[s] = counter
        counter += 1
        stack.append(s)
        bounds.append(state[s])
        verts = [s]
        while verts:
            v = verts[-1]
            gv = g[v]
            descended = False
            while gv:
                w = gv.pop()
                sw = state[w]
                if sw < 0:
                    continue
                if sw == 0:
                    state[w] = counter
                    counter += 1
                    stack.append(w)
                    bounds.append(state[w])
                    verts.append(w)
                    descended = True
                    break
                while bounds[-1] > sw:
                    bounds.pop()
            if descended:
                continue
            verts.pop()
            if bounds[-1] == state[v]:
                bounds.pop()
                mark = -(cid + 1)
                mirror = -(cid + 2)
                while True:
                    x = stack.pop()
                    state[x] = mark
                    y = -x
                    if state[y] == mark:
                        return False
                    if state[y] == 0:
                        state[y] = mirror
                    if x == v:
                        break
                cid += 2
    return True


def _gabow_compact(g, k):
    nn = 2 * k
    state = [0] * nn
    stack = []
    bounds = []
    counter = 1
    cid = 0
    for s in range(nn):
        if state[s] or not g[s]:
            continue
        state[s] = counter
        counter += 1
        stack.append(s)
        bounds.append(state[s])
        verts = [s]
        while verts:
            v = verts[-1]
            gv = g[v]
            descended = False
            while gv:
                w = gv.pop()
                sw = state[w]
                if sw < 0:
                    continue
                if sw == 0:
                    state[w] = counter
                    counter += 1
                    stack.append(w)
                    bounds.append(state[w])
                    verts.append(w)
                    descended = True
                    break
                while bounds[-1] > sw:
                    bounds.pop()
            if descended:
                continue
            verts.pop()
            if bounds[-1] == state[v]:
                bounds.pop()
                mark = -(cid + 1)
                mirror = -(cid + 2)
                while True:
                    x = stack.pop()
                    state[x] = mark
                    y = x ^ 1
                    if state[y] == mark:
                        return False
                    if state[y] == 0:
                        state[y] = mirror
                    if x == v:
                        break
                cid += 2
    return True


def satisfiable(ints, pos, n, m):
    end = pos + 2 * m
    if m >= n:
        g = [[] for _ in range(2 * n + 1)]
        it = iter(ints[pos:end])
        for a in it:
            b = next(it)
            if a == -b:
                continue
            g[-a].append(b)
            g[-b].append(a)
        return _gabow_literal(g, n)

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
    return _gabow_compact(g, k)


def solve_all(data):
    ints = _parse_ints(data)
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
