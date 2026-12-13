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
