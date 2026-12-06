# 2-SAT Sprint Solver

A fast 2-SAT solver written for the make.fun "The 64-Instance 2-SAT Sprint"
bounty. Python 3.13, standard library only.

## What it does

Reads a batch of 2-SAT instances and prints `SAT` or `UNSAT` for each one.

Input (whitespace separated integers):

```
T                number of instances (1..64)
N M              variables, clauses
a b              M clauses, each "literal a OR literal b" (negative = negated)
...              (repeated for every instance)
```

## How it works

Each instance becomes an implication graph with two nodes per variable
(one for the literal, one for its negation); a clause `(a OR b)` adds the
edges `¬a -> b` and `¬b -> a`. The instance is unsatisfiable exactly when
some variable and its negation end up in the same strongly connected
component. SCCs are computed with an iterative Tarjan pass that stops an
instance early as soon as a complementary pair is found in one component.

## Running

File mode (used by the grader): if `/input` exists, every
`/input/<id>.in` is solved and written to `/output/<id>.out`.

Otherwise it reads the batch from stdin and writes to stdout:

```
python3 main.py < sample.txt
```

Sample input:

```
2
3 4
1 2
-1 3
-2 -3
2 3
2 4
1 2
1 -2
-1 2
-1 -2
```

Sample output:

```
SAT
UNSAT
```

## License

MIT
