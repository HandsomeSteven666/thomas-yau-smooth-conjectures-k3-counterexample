# Thomas–Yau counterexample: partial Lean formalization

This directory contains a work-in-progress formalization of Xiuzhi Yang's proposed K3 counterexample to the **original smooth** Thomas–Yau conjectures. The original counterexample is **not yet kernel-closed**. This checkpoint does not revise the manuscript or settle the conjectures permitting singular representatives.

See [STATUS.md](STATUS.md) for the exact verified scope and remaining mathematical obligations. The R120 checkpoint includes the original compact Weierstrass quotient as an actual complex analytic manifold, the explicit compact elliptic torus homeomorphism, period exactness and the moving Hamiltonian construction, the actual deformed complex two-form and its rotations, and a global smooth positive definite Hermitian metric compatible with the actual deformed complex structure. These are components of the argument, not the final theorem.

## Reproduction

The sources use Lean **4.19.0** and Mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b` (the toolchain and manifest are pinned). Install the toolchain with elan, and from this directory run:

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake build
```

The Lake file lists the modules as separate roots. This matters: historical standalone versions intentionally share names of declarations, and are not meant to be imported all together into a single module. Several public Mathlib modules were compiled unchanged from the pinned sources when binary cache entries were absent; let Lake build those dependencies as needed. No machine-local paths, compiled artifacts, private logs, or unfinished proof drafts are included. The fresh full-project Lake invocation has not yet been independently replayed; this is a reproduction entry point rather than a claim of a completed whole-project CI run.

For the most recent geometric endpoints, after the dependencies are built:

```sh
lake env lean --trust=0 EllipticPeriodicTorusHomeo.lean
lake env lean --trust=0 K3ActualDeformedHamiltonianIsotopy.lean
lake env lean --trust=0 K3DeformActualRegularFibre.lean
lake env lean --trust=0 K3ComplexTwoVariableAnalytic.lean
lake env lean --trust=0 K3ActualHermitianSmooth.lean
```

The checked modules were compiled in stages with `lean --trust=0`. Audited declarations report only Lean's standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [CHECKED_MODULES.tsv](CHECKED_MODULES.tsv) enumerates the 341 source/object checkpoint modules plus four unchanged legacy sources already present on the prior public baseline. The listed SHA-256 values are for the **published source files**. Comment-only publication edits to a historical file are identified in [STATUS.md](STATUS.md) and [THIRD_PARTY_NOTICE.md](THIRD_PARTY_NOTICE.md). No independent third-party peer review is claimed.

The manuscript and computational supplementary files are in the repository root; this release adds formalization progress rather than replacing them.
