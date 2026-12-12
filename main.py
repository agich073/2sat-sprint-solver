import gc
import os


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


def _probe(r, epoch):
    q = [r]
    r.val = epoch
    for u in q:
        for v in u.neg:
            if v.val < epoch:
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


def _finish_sweep(n):
    nodes = _NODES
    epoch = _EPOCH[0]
    perm_true = epoch + 4 * n + 4
    result = True
    for r in nodes.values():
        if r.val != perm_true and r.neg.val != perm_true and (r or r.neg):
            q = _probe(r, epoch)
            epoch += 2
            if q is None:
                if not _force_true(r.neg, perm_true):
                    result = False
                    break
            else:
                for x in q:
                    x.val = perm_true
    for nd in nodes.values():
        del nd[:]
    _EPOCH[0] = perm_true + 2
    return result


def _finish_touched(touched, n):
    epoch = _EPOCH[0]
    perm_true = epoch + 4 * n + 4
    result = True
    for r in touched:
        if r.val == perm_true or r.neg.val == perm_true:
            continue
        q = _probe(r, epoch)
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
    _EPOCH[0] = perm_true + 2
    return result


def _solve_probe(data):
    out = []
    nodes = _NODES
    t = None
    n = m = 0
    rem = 0
    pending = None
    touched = None
    carry = b""
    W = 8192
    for off in range(0, len(data), W):
        chunk = carry + data[off:off + W]
        cut = chunk.rfind(b"\n")
        sp = chunk.rfind(b" ")
        if sp > cut:
            cut = sp
        if cut < 0:
            carry = chunk
            continue
        w_toks = chunk[:cut].split()
        carry = chunk[cut + 1:]
        wi = 0
        wlen = len(w_toks)
        while wi < wlen:
            if t is None:
                t = int(w_toks[wi])
                wi += 1
                if t == 0:
                    return out
                continue
            if rem == 0:
                if pending is None:
                    if wlen - wi < 2:
                        pending = w_toks[wi]
                        break
                    n = int(w_toks[wi])
                    m = int(w_toks[wi + 1])
                    wi += 2
                else:
                    n = int(pending)
                    m = int(w_toks[wi])
                    pending = None
                    wi += 1
                if m == 0:
                    out.append("SAT")
                    if len(out) == t:
                        return out
                    continue
                rem = m << 1
                touched = None if len(nodes) <= (n << 2) else []
                continue
            if pending is not None:
                a = pending
                b = w_toks[wi]
                pending = None
                wi += 1
                rem -= 1
                try:
                    na = nodes[a]
                    nb = nodes[b]
                except KeyError:
                    na = _node(a)
                    nb = _node(b)
                if touched is not None:
                    if not na:
                        touched.append(na)
                    if not nb:
                        touched.append(nb)
                na.append(nb)
                nb.append(na)
            avail = wlen - wi
            if avail > 0 and rem > 0:
                if avail >= rem:
                    it = iter(w_toks[wi:wi + rem])
                    wi += rem
                    rem = 0
                else:
                    take = avail & ~1
                    it = iter(w_toks[wi:wi + take]) if take else ()
                    rem -= take
                    if avail & 1:
                        pending = w_toks[-1]
                        rem -= 1
                    wi = wlen
                if touched is None:
                    for a, b in zip(it, it):
                        try:
                            na = nodes[a]
                            nb = nodes[b]
                        except KeyError:
                            na = _node(a)
                            nb = _node(b)
                        na.append(nb)
                        nb.append(na)
                else:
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
            if rem == 0:
                if touched is None:
                    result = _finish_sweep(n)
                else:
                    result = _finish_touched(touched, n)
                out.append("SAT" if result else "UNSAT")
                if len(out) == t:
                    return out
    if carry:
        w_toks = carry.split()
        wi = 0
        wlen = len(w_toks)
        while wi < wlen:
            if t is None:
                t = int(w_toks[wi])
                wi += 1
                continue
            if rem == 0:
                if pending is None:
                    n = int(w_toks[wi])
                    m = int(w_toks[wi + 1])
                    wi += 2
                else:
                    n = int(pending)
                    m = int(w_toks[wi])
                    pending = None
                    wi += 1
                if m == 0:
                    out.append("SAT")
                    continue
                rem = m << 1
                touched = None if len(nodes) <= (n << 2) else []
                continue
            if pending is not None:
                a = pending
                b = w_toks[wi]
                pending = None
                wi += 1
                rem -= 1
                try:
                    na = nodes[a]
                    nb = nodes[b]
                except KeyError:
                    na = _node(a)
                    nb = _node(b)
                if touched is not None:
                    if not na:
                        touched.append(na)
                    if not nb:
                        touched.append(nb)
                na.append(nb)
                nb.append(na)
            avail = wlen - wi
            if avail > 0 and rem > 0:
                take = avail if avail < rem else rem
                it = iter(w_toks[wi:wi + take])
                wi += take
                rem -= take
                if touched is None:
                    for a, b in zip(it, it):
                        try:
                            na = nodes[a]
                            nb = nodes[b]
                        except KeyError:
                            na = _node(a)
                            nb = _node(b)
                        na.append(nb)
                        nb.append(na)
                else:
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
            if rem == 0:
                if touched is None:
                    result = _finish_sweep(n)
                else:
                    result = _finish_touched(touched, n)
                out.append("SAT" if result else "UNSAT")
    return out


def solve_all(data):
    return _solve_probe(data)


def main():
    gc.disable()
    _exit = os._exit
    try:
        files = sorted(f for f in os.listdir("/input") if f.endswith(".in"))
    except OSError:
        files = None
    if files:
        os.makedirs("/output", exist_ok=True)
        for name in files:
            fd = os.open("/input/" + name, os.O_RDONLY)
            st = os.fstat(fd).st_size
            data = os.read(fd, st) if st > 0 else b""
            os.close(fd)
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
    data = b"".join(chunks)
    res = solve_all(data)
    payload = ("\n".join(res) + "\n").encode() if res else b""
    while payload:
        payload = payload[os.write(1, payload):]
    _exit(0)


if __name__ == "__main__":
    main()
