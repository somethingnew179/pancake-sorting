# Pancake sorting: a 13/12 lower bound

We prove that the worst-case number of unsigned prefix reversals satisfies **D(n) ≥ 26⌊n/24⌋ for every n ≥ 24**. In particular, the worst case requires at least (13/12)n − O(1) flips.

The proof uses reproducible computer checks for finitely many local cases. The full Lean formalization of 13/12 is still in progress.

[Preprint (PDF)](pancake-sorting-preprint-13-12.pdf) · [TeX and verifiers](pancake-sorting-arxiv-source-13-12.zip) · [Lean development snapshot and earlier results](STRONGER-BOUNDS.md)

# A 14/13 lower bound for pancake sorting

For ordinary unsigned prefix reversals, the worst-case number of flips on
$n$ pancakes is at least $14\lfloor n/13\rfloor-2$ for $n\ge39$.

- [Proof](pancake-14-13-proof.md)
- [Weak-block verifier](weak_verify.py)
- [Strong-block verifier](strong_verify.py)

From the repository root, run:

```sh
python3 weak_verify.py
python3 strong_verify.py
```

Both scripts use only Python's standard library. The weak check explores
152 states. The strong check rules out all nine finite cases. The last
lines should be `WEAK CAPSULE CERTIFICATE VERIFIED.` and
`ALL NINE REQUIRED NO CERTIFICATES VERIFIED.`, respectively.

## Lean formalization

The directory [lean/](lean/) contains the complete Lean 4.19.0 proof for
arbitrary sorting histories. See [the build instructions](lean/README.md).
The full theorem is `Pancake.pancake_diameter_lower_14_13`.
