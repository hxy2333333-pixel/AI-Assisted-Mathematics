# F7A — Time-optimal coordination of two translating discs

Frozen [PDF](paper/F7A_Paper_EN.pdf), [LaTeX](paper/F7A_Paper_EN.tex) and bibliography, 2026-12-17. Source: WAFR 2026 open problems, [source PDF](https://algorithmic-robotics.org/open_problems/WAFR_2026_Open_Problems.pdf), Section 2, two discs without obstacles.

Candidate exact minimum makespan for two labeled translating unit discs in an empty plane, unit maximum speed, permitted contact and feasible endpoints. Relative-coordinate reference path, constant dual price, pointwise support/calibration yield the core formula and attaining lift. Not a statement about obstacles, flow time, bounded acceleration or general robots. Related special cases appear in the published problem source; no priority is claimed.

## Reproduction
~~~
python3 verification/pass_around.py
# Optional floating-point / numerical diagnostics:
python3 verification/general_demo.py
python3 verification/verify_f7a_independent.py
python3 verification/f7a_independent_audit.py
cd lean
# Lean 4.36.0 & locked dependencies
lake exe cache get
lake build F7A
lake env lean F7A/Audit.lean
lake env lean IndependentClosure.lean
~~~
Optional Python diagnostics need NumPy/SciPy/mpmath. The first script uses standard-library exact rational arithmetic. From paper/ run pdflatex F7A_Paper_EN.tex, bibtex F7A_Paper_EN and pdfLaTeX twice. Required paper PDF figures are included; SVG and generator are separate. [Scope assessment](REVIEW.md) | [project AI disclosure](AI_DISCLOSURE.md). The 23-digit enclosure passed again during preparation. Original paper is preserved alongside its separate disclosure. Core results were independently machine checked; separate bit-complexity theorem is not included in Lean scope.
