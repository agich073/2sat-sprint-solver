"""Fast 2-SAT solver v10: DPLL with worklist propagation first,
pop-edge Tarjan SCC as a guaranteed fallback.

- Parse: CPython's C JSON scanner (_json used directly); fallback to
  map(int, split()).
- Each instance is first tried with DPLL: unit clauses seed a worklist
  propagation over the implication graph, decisions pick the
  highest-degree unassigned variable first, assignments are undone via
  a trail. Propagation work is budgeted; if the budget runs out the
  instance is handed to the Tarjan SCC pass, so the worst case stays
  linearithmic-free O(V + E) plus a bounded DPLL detour.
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


class _Abort(Exception):
    pass


def _dpll_literal(g, n, units, budget):
    val = [0] * (2 * n + 1)
    trail = []
    state = [0]

    sys.setrecursionlimit(1000000)

    def propagate(lit):
        val[lit] = 1
        val[-lit] = -1
        trail.append(lit)
        queue = [lit]
        while queue:
            x = queue.pop()
            for w in g[x]:
                state[0] += 1
                if state[0] > budget:
                    raise _Abort
                vw = val[w]
                if vw == 0:
                    val[w] = 1
                    val[-w] = -1
                    trail.append(w)
                    queue.append(w)
                elif vw == -1:
                    return False
        return True

    def undo(ckpt):
        while len(trail) > ckpt:
            w = trail.pop()
            val[w] = 0
            val[-w] = 0

    reps = list(range(1, n + 1))
    reps.sort(key=lambda v: -(len(g[v]) + len(g[-v])))

    def search(idx):
        while idx < n and val[reps[idx]] != 0:
            idx += 1
        if idx >= n:
            return True
        u = reps[idx]
        for lit in (u, -u):
            ckpt = len(trail)
            ok = propagate(lit)
            if ok and search(idx + 1):
                return True
            undo(ckpt)
        return False

    for u in units:
        if val[u] == -1:
            return False
        if val[u] == 0:
            ckpt = len(trail)
            if not propagate(u):
                return False
    return search(0)


def _dpll_compact(g, k, units, budget):
    nn = 2 * k
    val = [0] * nn
    trail = []
    state = [0]

    sys.setrecursionlimit(1000000)

    def propagate(lit):
        val[lit] = 1
        val[lit ^ 1] = -1
        trail.append(lit)
        queue = [lit]
        while queue:
            x = queue.pop()
            for w in g[x]:
                state[0] += 1
                if state[0] > budget:
                    raise _Abort
                vw = val[w]
                if vw == 0:
                    val[w] = 1
                    val[w ^ 1] = -1
                    trail.append(w)
                    queue.append(w)
                elif vw == -1:
                    return False
        return True

    def undo(ckpt):
        while len(trail) > ckpt:
            w = trail.pop()
            val[w] = 0
            val[w ^ 1] = 0

    reps = list(range(1, nn, 2))
    reps.sort(key=lambda v: -(len(g[v]) + len(g[v ^ 1])))

    def search(idx):
        while idx < k and val[reps[idx]] != 0:
            idx += 1
        if idx >= k:
            return True
        u = reps[idx]
        for lit in (u, u ^ 1):
            ckpt = len(trail)
            ok = propagate(lit)
            if ok and search(idx + 1):
                return True
            undo(ckpt)
        return False

    for u in units:
        if val[u] == -1:
            return False
        if val[u] == 0:
            if not propagate(u):
                return False
    return search(0)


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
        units = []
        edges = 0
        it = iter(ints[pos:end])
        for a in it:
            b = next(it)
            if a == -b:
                continue
            if a == b:
                units.append(a)
            g[-a].append(b)
            g[-b].append(a)
            edges += 2
        if edges == 0:
            return True
        # DPLL only reads g, so on abort the graph is intact for Tarjan.
        try:
            return _dpll_literal(g, n, units, 6 * edges + 50000)
        except _Abort:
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
    units = []
    edges = 0
    i = pos
    while i < end:
        a = ints[i]
        b = ints[i + 1]
        i += 2
        if a == -b:
            continue
        ca = cmap[a]
        cb = cmap[b]
        if ca == cb:
            units.append(ca)
        g[ca ^ 1].append(cb)
        g[cb ^ 1].append(ca)
        edges += 2
    if edges == 0:
        return True
    try:
        return _dpll_compact(g, k, units, 6 * edges + 50000)
    except _Abort:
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


def _run():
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


def main():
    # DPLL recursion depth can reach the number of variables; give it a
    # large-stack thread so deep searches cannot overflow the C stack.
    try:
        import threading

        threading.stack_size(512 * 1024 * 1024)
        errors = []

        def guarded():
            try:
                _run()
            except BaseException as exc:  # re-raised in the main thread
                errors.append(exc)

        th = threading.Thread(target=guarded)
        th.start()
        th.join()
        if errors:
            raise errors[0]
    except (ValueError, RuntimeError):
        _run()


if __name__ == "__main__":
    main()
