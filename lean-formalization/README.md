# Thomas–Yau counterexample: partial Lean formalization

This directory contains a work-in-progress formalization of the local and global
construction in Xiuzhi Yang's Thomas–Yau smooth-conjecture counterexample
manuscript. It does **not** constitute a kernel-checked proof of the original
conjecture's counterexample, and does not alter the manuscript.

The checked results include the actual real-period exactness on the smoothed
affine cubic and its scaling, the branch charts and doubled loops, the explicit
strong deformation retraction to a graph and its homotopy equivalence with a
bouquet, and an exact real primitive constructed by local path integration.
The actual small-scale annular square-root branch and the unique cutoff graph
equation (including the two collar identities) are checked. The annular graph
injectivity theorem requires the strict cubic perturbation bound as a
hypothesis; the bound for the actual cutoff graph has not yet been proved.
The compact Weierstrass model, its topological coordinate charts, pointwise
quaternionic and residue identities, and several local analytic and projection
lemmas are also checked. The full smooth global K3 construction and class
constraints, quantitative smooth cutoff and global embedded Lagrangian torus,
Hamiltonian isotopy, non-displaceability and stability against graded surgeries
remain to be formalized. No claim of peer review is made.

## Reproduction

Lean 4.19.0; Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Install the pinned toolchain using elan. From this directory run:

```sh
lake update
lake exe cache get
lake build
```

The build may need to compile additional Mathlib dependencies if the binary cache
does not contain them. No compiled objects, machine-local paths, or private
logs are included. The underlying mathematical modules were individually
checked with `lean --trust=0`; their audited declarations use only the standard
Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. The Lake wrapper
is provided for reproducibility; a fresh full-project Lake build has not yet
been independently replayed. Several standalone modules intentionally have
separate roots, rather than a global theorem importing all historical stages.
