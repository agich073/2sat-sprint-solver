"""Fast 2-SAT solver for the make.fun '64-Instance 2-SAT Sprint'.

Reads a batch of 2-SAT instances and prints SAT / UNSAT per instance.

Input format (whitespace separated integers):
    T
    N M
    a b        (M lines, literal a OR literal b; negative = negated)
    ...

Modes:
    - If /input exists, every /input/<id>.in file is solved and the
      result is written to /output/<id>.out (one line per instance).
    - Otherwise the batch is read from stdin and written to stdout.

Algorithm: implication graph + iterative Tarjan SCC.
A variable and its negation in the same SCC means UNSAT.
Tarjan runs in a single pass over the graph (no reversed graph needed)
and stops an instance early as soon as a complementary pair is found
inside one SCC.

Python 3.13, standard library only.
"""

import os
import sys


def satisfiable(n, seg):
    """seg: list of 2*M literal ints for one instance with n variables."""
    nn = 2 * n
    g = [[] for _ in range(nn)]

    # Build the implication graph.
    # Literal x -> node:  x > 0 -> 2x-1 (true),  x < 0 -> -2x-2 (false).
    # Negation of a node is node ^ 1.
    for i in range(0, len(seg), 2):
        a = seg[i]
        b = seg[i + 1]
        an = 2 * a - 1 if a > 0 else -2 * a - 2
        bn = 2 * b - 1 if b > 0 else -2 * b - 2
        if an == (bn ^ 1):
            continue  # clause (a OR -a): always true, adds no edges
        g[an ^ 1].append(bn)
        g[bn ^ 1].append(an)

    index = [-1] * nn
    low = [0] * nn
    comp = [-1] * nn
    onstack = bytearray(nn)
    stack = []
    counter = 0
    comp_id = 0

    for s in range(nn):
        if index[s] >= 0:
            continue
        index[s] = low[s] = counter
        counter += 1
        stack.append(s)
        onstack[s] = 1
        work_v = [s]
        work_i = [iter(g[s])]
        while work_v:
            v = work_v[-1]
            descended = False
            for w in work_i[-1]:
                iw = index[w]
                if iw < 0:
                    index[w] = low[w] = counter
                    counter += 1
                    stack.append(w)
                    onstack[w] = 1
                    work_v.append(w)
                    work_i.append(iter(g[w]))
                    descended = True
                    break
                elif onstack[w] and iw < low[v]:
                    low[v] = iw
            if descended:
                continue
            work_v.pop()
            work_i.pop()
            if work_v:
                p = work_v[-1]
                if low[v] < low[p]:
                    low[p] = low[v]
            if low[v] == index[v]:
                members = []
                while True:
                    w = stack.pop()
                    onstack[w] = 0
                    comp[w] = comp_id
                    members.append(w)
                    if w == v:
                        break
                for w in members:
                    if comp[w ^ 1] == comp_id:
                        return False
                comp_id += 1
    return True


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
        seg = ints[pos:pos + 2 * m]
        pos += 2 * m
        out.append("SAT" if satisfiable(n, seg) else "UNSAT")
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
