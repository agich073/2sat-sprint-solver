"""Fast 2-SAT solver v27: v26 + lazy map build.

The dense build no longer materialises the four mapped lists
(us, vs, nus, nvs); map objects stream straight into the two zip
append loops, which measured 2-4% faster across shapes. v26 also
disabled the cyclic GC at startup (~8% on large files).

Changes from v15:
- Build: literal -> vertex id conversion is done by two module-level
  lookup tables applied with map(table.__getitem__, ...) over strided
  slices of the parsed ints, so the per-clause sign branches and index
  arithmetic of v15's build loop move into C. Edges are then appended by
  two tight zip loops. Tautology clauses (a or -a) are no longer
  filtered; they only add self-loops, which the walk ignores.
- One 0-based Gabow walk (negation = id ^ 1) serves both the dense path
  and the sparse compaction path.
- Mid-walk UNSAT exit: when an edge reaches an active vertex w whose
  negation is also active and deeper on the DFS path
  (state[w ^ 1] > state[w]), then w reaches its negation along the path
  below it and its negation reaches w along the tree path, so they share
  a component and the instance is UNSAT on the spot.
"""

import gc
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


# Literal -> vertex id tables, indexed directly by the literal value
# (negative literals use Python's negative indexing: table[-v] reads
# slot 4001 - v). Positive literal v has id 2(v-1); negative literal
# -v has id 2(v-1)+1; negation is id ^ 1. _NEG gives the negated id.
_LIT = [0] * 4001
_NEG = [0] * 4001
for _v in range(1, 2001):
    _LIT[_v] = 2 * (_v - 1)
    _LIT[-_v] = 2 * (_v - 1) + 1
    _NEG[_v] = 2 * (_v - 1) + 1
    _NEG[-_v] = 2 * (_v - 1)


def _gabow(g, nn):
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
                if state[w ^ 1] > sw:
                    return False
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
        chunk = ints[pos:end]
        evens = chunk[0::2]
        odds = chunk[1::2]
        g = [[] for _ in range(2 * n)]
        for nu, v in zip(map(_NEG.__getitem__, evens),
                         map(_LIT.__getitem__, odds)):
            g[nu].append(v)
        for nv, u in zip(map(_NEG.__getitem__, odds),
                         map(_LIT.__getitem__, evens)):
            g[nv].append(u)
        return _gabow(g, 2 * n)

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
        else:
            continue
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
    return _gabow(g, 2 * k)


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
    gc.disable()
    _exit = os._exit
    if os.path.isdir("/input"):
        files = sorted(f for f in os.listdir("/input") if f.endswith(".in"))
        if files:
            os.makedirs("/output", exist_ok=True)
            for name in files:
                fd = os.open("/input/" + name, os.O_RDONLY)
                chunks = []
                while True:
                    chunk = os.read(fd, 1 << 20)
                    if not chunk:
                        break
                    chunks.append(chunk)
                os.close(fd)
                data = chunks[0] if len(chunks) == 1 else b"".join(chunks)
                res = solve_all(data)
                payload = ("\n".join(res) + "\n").encode() if res else b""
                fd = os.open("/output/" + name[:-3] + ".out",
                             os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o644)
                while payload:
                    payload = payload[os.write(fd, payload):]
                os.close(fd)
        _exit(0)
    chunks = []
    while True:
        chunk = os.read(0, 1 << 20)
        if not chunk:
            break
        chunks.append(chunk)
    data = chunks[0] if len(chunks) == 1 else b"".join(chunks)
    if data.strip():
        res = solve_all(data)
        payload = ("\n".join(res) + "\n").encode()
        while payload:
            payload = payload[os.write(1, payload):]
    _exit(0)


if __name__ == "__main__":
    main()
