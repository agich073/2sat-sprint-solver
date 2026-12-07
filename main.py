"""Fast 2-SAT solver v8.

- Parse: CPython's C JSON scanner (the _json accelerator used directly,
  avoiding the json package's import cost) over a comma-translated
  buffer; falls back to map(int, split()) if anything is off.
- Build: iterator-zip over clause pairs.
- SCC: Tarjan where adjacency edges are popped as they are consumed,
  so no neighbor-index bookkeeping is needed. Finished nodes get a
  negated index, which doubles as the on-stack test.
- Sparse instances (m < n) are compacted to appearing variables first.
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


def _tarjan_literal(g, n):
    size = 2 * n + 1
    index = [0] * size
    low = [0] * size
    comp = [-1] * size
    tstack = []
    counter = 1
    cid = 0
    for s in range(-n, n + 1):
        if s == 0 or index[s]:
            continue
        stack = [s]
        while stack:
            v = stack[-1]
            if index[v] == 0:
                index[v] = low[v] = counter
                counter += 1
                tstack.append(v)
            gv = g[v]
            descended = False
            while gv:
                w = gv.pop()
                iw = index[w]
                if iw == 0:
                    stack.append(w)
                    descended = True
                    break
                elif iw > 0 and iw < low[v]:
                    low[v] = iw
            if descended:
                continue
            stack.pop()
            if stack:
                p = stack[-1]
                if low[v] < low[p]:
                    low[p] = low[v]
            if low[v] == index[v]:
                while True:
                    w = tstack.pop()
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
    tstack = []
    counter = 1
    cid = 0
    for s in range(nn):
        if index[s]:
            continue
        stack = [s]
        while stack:
            v = stack[-1]
            if index[v] == 0:
                index[v] = low[v] = counter
                counter += 1
                tstack.append(v)
            gv = g[v]
            descended = False
            while gv:
                w = gv.pop()
                iw = index[w]
                if iw == 0:
                    stack.append(w)
                    descended = True
                    break
                elif iw > 0 and iw < low[v]:
                    low[v] = iw
            if descended:
                continue
            stack.pop()
            if stack:
                p = stack[-1]
                if low[v] < low[p]:
                    low[p] = low[v]
            if low[v] == index[v]:
                while True:
                    w = tstack.pop()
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
        it = iter(ints[pos:end])
        for a in it:
            b = next(it)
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
