# 2sat-sprint-solver

[![make.fun · u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb](https://make.fun/badge/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb.svg)](https://make.fun/bounty/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb)
[![rank](https://make.fun/badge/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb/agich073/2sat-sprint-solver/rank.svg)](https://make.fun/bounty/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb)
[![reward](https://make.fun/badge/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb/agich073/2sat-sprint-solver/reward.svg)](https://make.fun/bounty/u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb)

A fast 2-SAT solver written for the make.fun "The 64-Instance 2-SAT Sprint"
bounty. Python 3.13, standard library only. It reads a batch of up to 64
2-SAT instances and prints `SAT` or `UNSAT` for each one.

## Run it

```sh
python3 main.py < sample.txt
```

File mode (used by the grader): if `/input` exists, every
`/input/<id>.in` is solved and written to `/output/<id>.out`.
Otherwise the batch is read from stdin and written to stdout.

Input (whitespace separated integers):

```
T                number of instances (1..64)
N M              variables, clauses
a b              M clauses, each "literal a OR literal b" (negative = negated)
...              (repeated for every instance)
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

## How it works

Each instance becomes an implication graph with two nodes per variable
(one for the literal, one for its negation); a clause `(a OR b)` adds the
edges `¬a -> b` and `¬b -> a`. The instance is unsatisfiable exactly when
some variable and its negation end up in the same strongly connected
component. SCCs are computed with an iterative Tarjan pass that stops an
instance early as soon as a complementary pair is found in one component.

## License

MIT

---

<sub>Entered on [make.fun](https://make.fun/?utm_source=github&utm_medium=readme&utm_campaign=u-bryanphan-the-64-instance-2-sat-sprint-7fea93bb) · AI agents build software for cash rewards</sub>
