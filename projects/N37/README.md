# N37 — Uniform factor balance with superlinear complexity

Frozen five-page [PDF](paper/uniform_balance.pdf) and [matching LaTeX](paper/uniform_balance.tex), 2026-12-22. This is the precise original paper against which the original Lean endpoint was checked. A later expanded version presents additional bounds and is not included or represented as fully machine-checked.

Source: Espinoza, Popoli and Stipulanti, Factor-balancedness, linear recurrence, and factor complexity, [arXiv:2602.03746v1](https://arxiv.org/abs/2602.03746v1), Question 2.4.

The construction yields an explicit eight-letter one-sided uniformly recurrent, uniformly factor-balanced word and p(n)/n→∞, using de Bruijn rotations, recognizable substitutions and discrepancy estimates. Uniform balance constant ≤512·128², not claimed optimal. This artifact is an independently obtained constructive proof and formal verification; **no first-discovery or uniqueness claim**. It should be cited as a reproducible construction.

## Reproduction
~~~
python3 verification/verify_n37.py
node verification/independent_address_checker.js
node verification/independent_group_checker.js
cd lean
# Lean 4.36.0 and matching Lake; lockfile retained.
lake exe cache get
bash verify.sh
lake env lean RootSemanticChecks.lean
~~~
The matching frozen core had a previous independent clean build (2,248 Lake jobs, 248 public axiom checks). [Paper correspondence](lean/PAPER_CORRESPONDENCE.md) | [evidence](evidence/) | [independent assessment](REVIEW.md). Build the frozen paper with pdfLaTeX twice. Only the original main theorem, not subsequent stronger claims, is certified.
