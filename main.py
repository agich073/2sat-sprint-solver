import gc
import os
_INT_SRC = '_LIT = None\n_NEG = None\n\ndef _init_int():\n    global _LIT, _NEG\n    if _LIT is not None:\n        return\n    lit = [0] * 4001\n    neg = [0] * 4001\n    for v in range(1, 2001):\n        lit[v] = 2 * (v - 1)\n        lit[-v] = 2 * (v - 1) + 1\n        neg[v] = 2 * (v - 1) + 1\n        neg[-v] = 2 * (v - 1)\n    _LIT = lit\n    _NEG = neg\n\ndef _gabow(g, nn):\n    state = [0] * nn\n    stack = []\n    bounds = []\n    counter = 1\n    cid = 0\n    for s in range(nn):\n        if state[s] or not g[s]:\n            continue\n        state[s] = counter\n        counter += 1\n        stack.append(s)\n        bounds.append(state[s])\n        verts = [s]\n        while verts:\n            v = verts[-1]\n            gv = g[v]\n            descended = False\n            while gv:\n                w = gv.pop()\n                sw = state[w]\n                if sw < 0:\n                    continue\n                if sw == 0:\n                    state[w] = counter\n                    counter += 1\n                    stack.append(w)\n                    bounds.append(state[w])\n                    verts.append(w)\n                    descended = True\n                    break\n                if state[w ^ 1] > sw:\n                    return False\n                while bounds[-1] > sw:\n                    bounds.pop()\n            if descended:\n                continue\n            verts.pop()\n            if bounds[-1] == state[v]:\n                bounds.pop()\n                mark = -(cid + 1)\n                mirror = -(cid + 2)\n                while True:\n                    x = stack.pop()\n                    state[x] = mark\n                    y = x ^ 1\n                    if state[y] == mark:\n                        return False\n                    if state[y] == 0:\n                        state[y] = mirror\n                    if x == v:\n                        break\n                cid += 2\n    return True\n\ndef _gabow_nd(g, nn):\n    state = [0] * nn\n    stack = []\n    bounds = []\n    counter = 1\n    cid = 0\n    for s in range(nn):\n        if state[s] or not g[s]:\n            continue\n        state[s] = counter\n        counter += 1\n        stack.append(s)\n        bounds.append(state[s])\n        verts = [s]\n        curs = [len(g[s])]\n        while verts:\n            v = verts[-1]\n            gv = g[v]\n            ci = curs[-1]\n            descended = False\n            while ci > 0:\n                ci -= 1\n                w = gv[ci]\n                sw = state[w]\n                if sw < 0:\n                    continue\n                if sw == 0:\n                    state[w] = counter\n                    counter += 1\n                    stack.append(w)\n                    bounds.append(state[w])\n                    curs[-1] = ci\n                    verts.append(w)\n                    curs.append(len(g[w]))\n                    descended = True\n                    break\n                if state[w ^ 1] > sw:\n                    return False\n                while bounds[-1] > sw:\n                    bounds.pop()\n            if descended:\n                continue\n            verts.pop()\n            curs.pop()\n            if bounds[-1] == state[v]:\n                bounds.pop()\n                mark = -(cid + 1)\n                mirror = -(cid + 2)\n                while True:\n                    x = stack.pop()\n                    state[x] = mark\n                    y = x ^ 1\n                    if state[y] == mark:\n                        return False\n                    if state[y] == 0:\n                        state[y] = mirror\n                    if x == v:\n                        break\n                cid += 2\n    return True\n\ndef _build_into(ints, pos, end, g):\n    neg = _NEG\n    lit = _LIT\n    for i in range(pos, end, 2):\n        a = ints[i]\n        b = ints[i + 1]\n        g[neg[a]].append(lit[b])\n        g[neg[b]].append(lit[a])\n    return g\n\ndef _dense_solve(ints, pos, n, m):\n    end = pos + 2 * m\n    g = [[] for _ in range(2 * n)]\n    neg = _NEG\n    lit = _LIT\n    for i in range(pos, end, 2):\n        a = ints[i]\n        b = ints[i + 1]\n        g[neg[a]].append(lit[b])\n        g[neg[b]].append(lit[a])\n    return _gabow(g, 2 * n)\n\ndef satisfiable(ints, pos, n, m):\n    end = pos + 2 * m\n    if m > 3 * n:\n        m1 = int(1.4 * n)\n        g = [[] for _ in range(2 * n)]\n        _build_into(ints, pos, pos + 2 * m1, g)\n        if not _gabow_nd(g, 2 * n):\n            return False\n        _build_into(ints, pos + 2 * m1, pos + 2 * m, g)\n        return _gabow(g, 2 * n)\n    if m >= n:\n        return _dense_solve(ints, pos, n, m)\n\n    used = bytearray(n + 1)\n    i = pos\n    while i < end:\n        a = ints[i]\n        b = ints[i + 1]\n        i += 2\n        used[a if a > 0 else -a] = 1\n        used[b if b > 0 else -b] = 1\n    cmap = [0] * (2 * n + 1)\n    k = 0\n    for v in range(1, n + 1):\n        if used[v]:\n            cmap[v] = 2 * k + 1\n            cmap[-v] = 2 * k\n        else:\n            continue\n        k += 1\n    if k == 0:\n        return True\n    g = [[] for _ in range(2 * k)]\n    i = pos\n    while i < end:\n        a = ints[i]\n        b = ints[i + 1]\n        i += 2\n        if a == -b:\n            continue\n        ca = cmap[a]\n        cb = cmap[b]\n        g[ca ^ 1].append(cb)\n        g[cb ^ 1].append(ca)\n    return _gabow(g, 2 * k)\n\n'

class _Node(list):
    __slots__ = ("neg", "val")


_NODES = {}
_EPOCH = [2]


def _node(tok):
    nd = _NODES.get(tok)
    if nd is None:
        nd = _Node()
        nt = tok[1:] if tok[:1] == b"-" else b"-" + tok
        nn = _Node()
        nd.neg = nn
        nn.neg = nd
        nd.val = 0
        nn.val = 0
        _NODES[tok] = nd
        _NODES[nt] = nn
    return nd


def _probe(r, epoch, perm_true):
    q = [r]
    r.val = epoch
    for u in q:
        for v in u.neg:
            vv = v.val
            if vv < epoch:
                if vv == perm_true:
                    continue
                if v.neg.val == epoch:
                    return None
                v.val = epoch
                q.append(v)
    return q


def _force_true(r, perm_true):
    q = [r]
    r.val = perm_true
    for u in q:
        for v in u.neg:
            if v.val != perm_true:
                if v.neg.val == perm_true:
                    return False
                v.val = perm_true
                q.append(v)
    return True


def _solve_sweep(toks, pos, n, m):
    end = pos + 2 * m
    nodes = _NODES
    it = iter(toks[pos:end])
    for a, b in zip(it, it):
        try:
            na = nodes[a]
            nb = nodes[b]
        except KeyError:
            na = _node(a)
            nb = _node(b)
        na.append(nb)
        nb.append(na)
    epoch_box = _EPOCH
    perm_true = epoch_box[0]
    epoch = perm_true + 2
    result = True
    for r in nodes.values():
        if r.val != perm_true and r.neg.val != perm_true and (r or r.neg):
            q = _probe(r, epoch, perm_true)
            epoch += 2
            if q is None:
                if not _force_true(r.neg, perm_true):
                    result = False
                    break
            else:
                for x in q:
                    x.val = perm_true
        del r[:]
    if not result:
        for nd in nodes.values():
            del nd[:]
    epoch_box[0] = epoch
    return result


def _solve_touched(toks, pos, n, m):
    touched = []
    end = pos + 2 * m
    nodes = _NODES
    it = iter(toks[pos:end])
    for a, b in zip(it, it):
        try:
            na = nodes[a]
            nb = nodes[b]
        except KeyError:
            na = _node(a)
            nb = _node(b)
        if not na:
            touched.append(na)
        na.append(nb)
        if not nb:
            touched.append(nb)
        nb.append(na)
    epoch_box = _EPOCH
    perm_true = epoch_box[0]
    epoch = perm_true + 2
    result = True
    for r in touched:
        if r.val == perm_true or r.neg.val == perm_true:
            continue
        q = _probe(r, epoch, perm_true)
        epoch += 2
        if q is None:
            if not _force_true(r.neg, perm_true):
                result = False
                break
        else:
            for x in q:
                x.val = perm_true
    for nd in touched:
        del nd[:]
    epoch_box[0] = epoch
    return result


def _solve_instance(toks, pos, n, m):
    if n >= 400:
        return _solve_sweep(toks, pos, n, m)
    return _solve_touched(toks, pos, n, m)


def _solve_probe(data):
    toks = []
    pos = 0
    t = None
    need = None
    n = m = 0
    out = []
    carry = b""
    W = 4096
    for off in range(0, len(data), W):
        chunk = carry + data[off:off + W]
        cut = chunk.rfind(b"\n")
        sp = chunk.rfind(b" ")
        if sp > cut:
            cut = sp
        if cut < 0:
            carry = chunk
            continue
        toks.extend(chunk[:cut].split())
        carry = chunk[cut + 1:]
        while True:
            if t is None:
                if not toks:
                    break
                t = int(toks[0])
                pos = 1
                continue
            if need is None:
                if len(toks) - pos < 2:
                    break
                n = int(toks[pos])
                m = int(toks[pos + 1])
                need = 2 + 2 * m
            if len(toks) - pos < need:
                break
            out.append("SAT" if _dispatch(toks, pos + 2, n, m) else "UNSAT")
            pos += need
            need = None
            if len(out) == t:
                return out
            if pos > 8192:
                del toks[:pos]
                pos = 0
    if carry:
        toks.extend(carry.split())
    while t is not None and len(out) < t:
        if need is None:
            n = int(toks[pos])
            m = int(toks[pos + 1])
            need = 2 + 2 * m
        out.append("SAT" if _dispatch(toks, pos + 2, n, m) else "UNSAT")
        pos += need
        need = None
    return out


_INT_SAT = None


def _dispatch(toks, pos, n, m):
    global _INT_SAT
    if n > 700 and m * 5 > n * 11:
        if _INT_SAT is None:
            ns = {"gc": gc, "os": os}
            exec(_INT_SRC, ns)
            ns["_init_int"]()
            _INT_SAT = ns["satisfiable"]
        ints = list(map(int, toks[pos:pos + 2 * m]))
        return _INT_SAT(ints, 0, n, m)
    return _solve_instance(toks, pos, n, m)


def solve_all(data):
    return _solve_probe(data)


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
