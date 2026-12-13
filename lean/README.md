# A 14/13 lower bound for ordinary pancake sorting

This Lean 4.19.0 development proves that on \(n\ge39\) labels a permutation
requires at least \(14\lfloor n/13\rfloor-2\) unsigned prefix reversals.
Equivalently the pancake graph diameter is at least \((14/13)n-O(1)\).
The theorem is about **all** sorting histories of the explicit witness.

The public entry point is `Pancake.pancake_diameter_lower_14_13` in
`PancakeLowerBound.lean`. The explicit permutation is
`Pancake.paddedWitness n`; `Pancake.pancake_sorting_lower_14_13` bounds
every operation sequence that sorts that permutation. The executable
model uses zero-based labels and reverses the requested prefix, clamping
oversize requests to the length of the stack.

## Build and verification

Install Lean 4.19.0 (with its standard library; Mathlib is not required).
With Lean on your PATH, run:

```sh
bash check.sh
```

You can also set `LEAN=/path/to/lean`. The script uses a clean temporary
build directory so pre-existing `.olean` files cannot mask a dependency.
`ReleaseAudit.lean` checks the final theorem against the advertised type.
There are no `sorry` placeholders. Transitive axioms of the release theorem
are `propext`, `Classical.choice`, `Lean.ofReduceBool`, and `Quot.sound`.
The finite graph certificates rely on Lean's native evaluation, so this
is not a kernel-only verification.

## Proof structure

- The weak atlas classifies zero-fee excursions. They erase jointly into
  an actual ranked sorting path, which preserves the sewn adjacencies
  and signed top visits. The fee ledger transfers the unaffected weak
  charges; each detached connector can affect at most one other region.
- The strong atlas excludes low-fee paths with zero, one, or two required
  visits. Injective renaming of temporary exterior vertices and an
  exact physical fee reserve lift these finite exclusions to arbitrary
  real sorting histories. Markers count with at most one boundary loss.
- The reduced and original flip counts and the weak and strong fee sums
  give the 14-per-13 lower bound. Restricting flips to the witness labels
  handles the finite remainder in the announced bound.
