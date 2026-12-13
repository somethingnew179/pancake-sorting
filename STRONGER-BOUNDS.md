# Stronger lower bounds for ordinary pancake sorting

The existing [14/13 proof](lean/) is the completed Lean formalization. The materials below are separate and do not change that release.

| Result | Paper and checker sources | Lean |
| --- | --- | --- |
| 13/12 | [Preprint](pancake-sorting-preprint-13-12.pdf) · [TeX and verifiers](pancake-sorting-arxiv-source-13-12.zip) | Partial |
| 41/38 | [Earlier TeX and verifiers](pancake-sorting-arxiv-source-41-38.zip) | Partial |

The latest preprint proves the computer-assisted lower bound `D(n) ≥ 26 floor(n/24)` for `n ≥ 24` and includes reproducible local checks. The [Lean development snapshot](pancake-sorting-lean-wip-41-38-13-12.zip) includes the in-progress formalizations of both stronger bounds, with build instructions and current limitations. The complete 13/12 theorem is **not** yet verified in Lean.
