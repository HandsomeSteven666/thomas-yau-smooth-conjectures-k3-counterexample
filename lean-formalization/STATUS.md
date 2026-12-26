# Formalization status — R120

**Partial formalization, not a completed proof of the original Thomas–Yau counterexample.** The mathematically intended target remains the original smooth graded-Lagrangian stability/existence and flow conjectures specified in the manuscript; this does not address strengthened categories with singular representatives.

| Checked construction | Representative Lean module / declaration |
|---|---|
| Exact original real period on the smooth affine cubic, global continuous primitive, actual local derivative and scaling | `ActualPeriodExactness.lean`, `ScaledPeriodExactness.lean` |
| Explicit cusp-preserving weighted Darboux coordinate, annulus cutoff, quantitative embedding and actual compact replacement | `K3WeightedJacobian.lean`, `AnnulusActualEmbed.lean`, `K3GlobalFamily.lean` |
| Compact elliptic curve, actual eight triangular faces, cellular incidence and actual homeomorphism to the product of two circles | `EllipticActualCW.lean`, `EllipticCellularH1Rank.lean`, `EllipticPeriodicTorusHomeo.lean` (the torus homeomorphism is explicit, not merely a cell count) |
| Original two loops carried to actual torus coordinates, signed local crossing and chart-orientation compatibility | `EllipticTorusIntegralLoopHom.lean`, `EllipticOrientedChordTransition.lean` (not a claim of a full singular-`H₁` comparison) |
| Actual compact Weierstrass quotient, smooth atlas, global Hamiltonian extension and flow, and compatible smooth ambient isotopy | `K3ActualSmoothAtlas.lean`, `K3ActualHamiltonianIsotopy.lean`, `K3ActualDeformedHamiltonianIsotopy.lean` |
| Actual deformed complex two-form, exterior derivative zero, pointwise complex structure and Nijenhuis tensor | `K3DeformComplexClosed.lean`, `K3DeformNijenhuis.lean` |
| Actual global deformed complex chart cover, actual transition analyticity by bivariate Cauchy series and homogeneous regrouping | `K3ComplexTwoVariableAnalytic.lean`, `actualDeformedAnalyticManifold` (the same quotient topology and actual charted space have an `IsManifold` structure of analytic order `ω`) |
| Actual regular finite fibre locally a complex embedded curve; its vertical tangent is Lagrangian for every nonzero real rotation of the complex form | `K3DeformActualRegularFibre.lean`, `K3DeformFibreLagrangian.lean` |
| Rotated real symplectic packet forms smooth, closed, compatible and nondegenerate | `K3DeformRotatedSymplectic.lean` |
| Actual global Hermitian metric using finite subordinate smooth partition of unity on the original compact model, exact derivative transport; real bilinearity, symmetry, positivity, actual-`I` compatibility and smoothness | `K3ActualMetricWeights.lean`, `K3ActualMetricTransport.lean`, `K3ActualHermitianMetric.lean`, `K3ActualHermitianSmooth.lean`, `actualHermitian_smooth` |

## Outstanding obligations

* The actual normalized quaternionic metric and companion almost complex structures still require explicit formal construction. A global hyperkähler/Calabi–Yau metric with the manuscript's geometric properties is not established by the Hermitian metric alone.
* The fixed smooth fibre non-displaceability argument still requires the actual relative-period comparison/countability and holomorphic-disc/sphere exclusion together with the analytic displacement-energy bound. Chekanov's theorem is not formalized here.
* The complete homological/intersection and stability/indecomposability argument (all relevant graded connected sums), and the final obstruction to every smooth special Lagrangian representative in the given Hamiltonian class, are not closed end-to-end.
* Nothing here proves the full original Thomas–Yau conjectures or fully formalizes their proposed counterexample, the more general singular or categorical versions, or flow existence and uniqueness.

## Verification provenance

The R83–R120 staged checkpoint archive supplied 341 matched source/object modules. The earlier public repository retains four additional legacy Lean sources. Public `GraphHomeo.lean` retains its previous comment-only-cleaned form, and `EllipticRankNullityDomain.lean` has an added publication attribution comment (see [THIRD_PARTY_NOTICE.md](THIRD_PARTY_NOTICE.md)). Neither comment edit changes the Lean declarations. No drafts, unverified source changes, compiled objects, or private logs were published.

The final bivariate analytic atlas module `K3ComplexTwoVariableAnalytic.lean` was independently recompiled from the archived sources and verified dependencies during R120. R120's four metric modules passed the Lean kernel and their source/object archive was independently read back and hash checked; those four modules have not each been independently cold recompiled. The project-wide fresh Lake replay remains outstanding. No extra geometric theorem was introduced as an axiom to fill these gaps.
