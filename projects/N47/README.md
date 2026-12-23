# N47 — A sharp spectral bound for pointwise stabilization of switched linear systems

Frozen [PDF](paper/n47_manuscript.pdf) and [LaTeX](paper/n47_manuscript.tex), 2026-12-22. Baseline: Dettmann–Zhang, Stabilizability and lower spectral radius for linear switched systems with singular matrices, [arXiv:2509.17799v4](https://arxiv.org/abs/2509.17799v4), Theorem 2.6 and Section 7.

For m≥2 real matrices with positive lower spectral radius q, pointwise stabilizability radius r and upper radius H, the manuscript derives the sharp universal infimum r/q=1/m (not attained by a single such finite family) and sharper bound x+x²/y ≤ log m for x=log(q/r), y=log(H/q)>0. Minimum word rank adds a further cap; H=q implies r=q. Sharpness is over unrestricted finite ambient dimensions, not a fixed dimension. Finite checks confirm construction mechanisms but are not independent proofs of the general theorem. Priority requires expert scrutiny.

## Reproduction
From this directory with Node.js (BigInt):
~~~
node verification/n47_independent_macro.js
node verification/n47_independent_paths.js
~~~
Both ran successfully again during preparation; see [logs](evidence/). Build LaTeX: cd paper and pdflatex n47_manuscript.tex twice. No Lean project exists. [Independent assessment](REVIEW.md).
