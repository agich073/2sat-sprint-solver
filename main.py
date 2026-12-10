import gc
import os
_INT_SRC = '_TT = {32: ",", 10: ",", 9: ",", 13: ","}\n\nclass _Ctx:\n    pass\n\n_scan = None\n_LIT = None\n_NEG = None\n\ndef _init_int():\n    global _scan, _LIT, _NEG\n    if _LIT is not None:\n        return\n    try:\n        import _json\n\n        ctx = _Ctx()\n        ctx.object_hook = None\n        ctx.parse_float = float\n        ctx.parse_int = int\n        ctx.parse_constant = None\n        ctx.object_pairs_hook = None\n        ctx.memo = {}\n        ctx.strict = True\n        _scan = _json.make_scanner(ctx)\n    except Exception:\n        _scan = None\n    lit = [0] * 4001\n    neg = [0] * 4001\n    for v in range(1, 2001):\n        lit[v] = 2 * (v - 1)\n        lit[-v] = 2 * (v - 1) + 1\n        neg[v] = 2 * (v - 1) + 1\n        neg[-v] = 2 * (v - 1)\n    _LIT = lit\n    _NEG = neg\n\ndef _parse_ints(data):\n    if _scan is not None:\n        try:\n            return _scan("[" + data.decode().rstrip().translate(_TT) + "]", 0)[0]\n        except Exception:\n            pass\n    return list(map(int, data.split()))\n\ndef _gabow(g, nn):\n    state = [0] * nn\n    stack = []\n    bounds = []\n    counter = 1\n    cid = 0\n    for s in range(nn):\n        if state[s] or not g[s]:\n            continue\n        state[s] = counter\n        counter += 1\n        stack.append(s)\n        bounds.append(state[s])\n        verts = [s]\n        while verts:\n            v = verts[-1]\n            gv = g[v]\n            descended = False\n            while gv:\n                w = gv.pop()\n                sw = state[w]\n                if sw < 0:\n                    continue\n                if sw == 0:\n                    state[w] = counter\n                    counter += 1\n                    stack.append(w)\n                    bounds.append(state[w])\n                    verts.append(w)\n                    descended = True\n                    break\n                if state[w ^ 1] > sw:\n                    return False\n                while bounds[-1] > sw:\n                    bounds.pop()\n            if descended:\n                continue\n            verts.pop()\n            if bounds[-1] == state[v]:\n                bounds.pop()\n                mark = -(cid + 1)\n                mirror = -(cid + 2)\n                while True:\n                    x = stack.pop()\n                    state[x] = mark\n                    y = x ^ 1\n                    if state[y] == mark:\n                        return False\n                    if state[y] == 0:\n                        state[y] = mirror\n                    if x == v:\n                        break\n                cid += 2\n    return True\n\ndef _gabow_nd(g, nn):\n    state = [0] * nn\n    stack = []\n    bounds = []\n    counter = 1\n    cid = 0\n    for s in range(nn):\n        if state[s] or not g[s]:\n            continue\n        state[s] = counter\n        counter += 1\n        stack.append(s)\n        bounds.append(state[s])\n        verts = [s]\n        curs = [len(g[s])]\n        while verts:\n            v = verts[-1]\n            gv = g[v]\n            ci = curs[-1]\n            descended = False\n            while ci > 0:\n                ci -= 1\n                w = gv[ci]\n                sw = state[w]\n                if sw < 0:\n                    continue\n                if sw == 0:\n                    state[w] = counter\n                    counter += 1\n                    stack.append(w)\n                    bounds.append(state[w])\n                    curs[-1] = ci\n                    verts.append(w)\n                    curs.append(len(g[w]))\n                    descended = True\n                    break\n                if state[w ^ 1] > sw:\n                    return False\n                while bounds[-1] > sw:\n                    bounds.pop()\n            if descended:\n                continue\n            verts.pop()\n            curs.pop()\n            if bounds[-1] == state[v]:\n                bounds.pop()\n                mark = -(cid + 1)\n                mirror = -(cid + 2)\n                while True:\n                    x = stack.pop()\n                    state[x] = mark\n                    y = x ^ 1\n                    if state[y] == mark:\n                        return False\n                    if state[y] == 0:\n                        state[y] = mirror\n                    if x == v:\n                        break\n                cid += 2\n    return True\n\ndef _build_into(ints, pos, end, g):\n    neg = _NEG\n    lit = _LIT\n    for i in range(pos, end, 2):\n        a = ints[i]\n        b = ints[i + 1]\n        g[neg[a]].append(lit[b])\n        g[neg[b]].append(lit[a])\n    return g\n\ndef _dense_solve(ints, pos, n, m):\n    end = pos + 2 * m\n    g = [[] for _ in range(2 * n)]\n    neg = _NEG\n    lit = _LIT\n    for i in range(pos, end, 2):\n        a = ints[i]\n        b = ints[i + 1]\n        g[neg[a]].append(lit[b])\n        g[neg[b]].append(lit[a])\n    return _gabow(g, 2 * n)\n\ndef satisfiable(ints, pos, n, m):\n    end = pos + 2 * m\n    if m > 3 * n:\n        m1 = int(1.4 * n)\n        g = [[] for _ in range(2 * n)]\n        _build_into(ints, pos, pos + 2 * m1, g)\n        if not _gabow_nd(g, 2 * n):\n            return False\n        _build_into(ints, pos + 2 * m1, pos + 2 * m, g)\n        return _gabow(g, 2 * n)\n    if m >= n:\n        return _dense_solve(ints, pos, n, m)\n\n    used = bytearray(n + 1)\n    i = pos\n    while i < end:\n        a = ints[i]\n        b = ints[i + 1]\n        i += 2\n        used[a if a > 0 else -a] = 1\n        used[b if b > 0 else -b] = 1\n    cmap = [0] * (2 * n + 1)\n    k = 0\n    for v in range(1, n + 1):\n        if used[v]:\n            cmap[v] = 2 * k + 1\n            cmap[-v] = 2 * k\n        else:\n            continue\n        k += 1\n    if k == 0:\n        return True\n    g = [[] for _ in range(2 * k)]\n    i = pos\n    while i < end:\n        a = ints[i]\n        b = ints[i + 1]\n        i += 2\n        if a == -b:\n            continue\n        ca = cmap[a]\n        cb = cmap[b]\n        g[ca ^ 1].append(cb)\n        g[cb ^ 1].append(ca)\n    return _gabow(g, 2 * k)\n\ndef _solve_int(data):\n    _init_int()\n    ints = _parse_ints(data)\n    if not ints:\n        return []\n    t = ints[0]\n    pos = 1\n    out = []\n    for _ in range(t):\n        n = ints[pos]\n        m = ints[pos + 1]\n        pos += 2\n        out.append("SAT" if satisfiable(ints, pos, n, m) else "UNSAT")\n        pos += 2 * m\n    return out\n'

_INT_SOLVE = None


def _solve_int(data):
    global _INT_SOLVE
    if _INT_SOLVE is None:
        ns = {"gc": gc, "os": os}
        exec(_INT_SRC, ns)
        _INT_SOLVE = ns["_solve_int"]
    return _INT_SOLVE(data)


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
        for v in u:
            vv = v.val
            if vv == epoch or vv == perm_true:
                continue
            nv = v.neg.val
            if nv == epoch or nv == perm_true:
                return None
            v.val = epoch
            q.append(v)
    return q


def _solve_instance(toks, pos, n, m):
    touched = []
    end = pos + 2 * m
    nodes = _NODES
    for a, b in zip(toks[pos:end:2], toks[pos + 1:end:2]):
        try:
            na = nodes[a]
            nb = nodes[b]
        except KeyError:
            na = _node(a)
            nb = _node(b)
        src = na.neg
        if not src:
            touched.append(src)
        src.append(nb)
        src = nb.neg
        if not src:
            touched.append(src)
        src.append(na)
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
            q = _probe(r.neg, epoch, perm_true)
            epoch += 2
            if q is None:
                result = False
                break
        for x in q:
            x.val = perm_true
    for nd in touched:
        del nd[:]
    epoch_box[0] = epoch
    return result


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
            out.append("SAT" if _solve_instance(toks, pos + 2, n, m) else "UNSAT")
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
        out.append("SAT" if _solve_instance(toks, pos + 2, n, m) else "UNSAT")
        pos += need
        need = None
    return out


def solve_all(data):
    toks = data[:32768].split()
    if len(data) > 32768 and toks:
        toks.pop()
    if len(toks) >= 3:
        try:
            pos = 1
            sum_n = 0
            sum_m = 0
            cnt = 0
            while pos + 1 < len(toks) and cnt < 64:
                n = int(toks[pos])
                m = int(toks[pos + 1])
                sum_n += n
                sum_m += m
                cnt += 1
                pos += 2 + 2 * m
            if cnt and (sum_m <= 2.2 * sum_n or sum_n <= 700 * cnt):
                return _solve_probe(data)
        except ValueError:
            pass
    return _solve_int(data)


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
