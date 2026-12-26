import K3EllipticFamily
open scoped Topology
noncomputable section
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart
namespace ThomasYauInner

def compactEllipticProjection (c s : ℝ) : OnePoint (Scaled c s)→OnePoint ℂ :=
  OnePoint.map (fun p : Scaled c s => p.val.1)

theorem scaled_projection_compact_preimage (c s : ℝ) (hs : s≠0) (hc : c∈Ioo (0:ℝ) 1)
    (K : Set ℂ) (hK : IsCompact K) :
    IsCompact ((fun p : Scaled c s => p.val.1) ⁻¹' K) := by
  obtain ⟨M,hM⟩ := (hK.image continuous_norm).bddAbove
  let R := max (max 1 |s| * 2) (max M 1)
  have hR : 0<R := by dsimp [R]; linarith [le_max_left (max 1 |s| * 2) (max M 1),le_max_left (1:ℝ) |s|]
  have hR1 : 1≤R := by dsimp [R]; linarith [le_max_left (max 1 |s| * 2) (max M 1),le_max_left (1:ℝ) |s|]
  have hRs : 2*|s|≤R := by dsimp [R]; linarith [le_max_left (max 1 |s| * 2) (max M 1),le_max_right (1:ℝ) |s|]
  have hss : s^2≤R^2/4 := by nlinarith [sq_abs s,mul_nonneg (sub_nonneg.mpr hRs) (show 0≤R+2*|s| by positivity)]
  let E : Set (Scaled c s) := {p | ‖p.val.1‖≤R^2}
  have hE : IsCompact E := by
    have hh : IsCompact (innerPiece c s R) := innerPiece_compact c s R R ⟨hc.1.le,hc.2.le⟩ hR le_rfl hss
    haveI : CompactSpace (innerPiece c s R) := isCompact_iff_compactSpace.mp hh
    let e := scaledInnerHomeo c s R
    haveI : CompactSpace E := e.symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hsub : ((fun p : Scaled c s => p.val.1) ⁻¹' K)⊆E := by
    intro p hp
    have hh : ‖p.val.1‖≤M := hM ⟨p.val.1,hp,rfl⟩
    change ‖p.val.1‖≤R^2
    have hm : M≤R := (le_max_left _ _).trans (le_max_right _ _)
    nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  exact hE.of_isClosed_subset (hK.isClosed.preimage (continuous_fst.comp continuous_subtype_val)) hsub

theorem compactEllipticProjection_cont (c s : ℝ) (hs : s≠0) (hc : c∈Ioo (0:ℝ) 1) :
    Continuous (compactEllipticProjection c s) := by
  apply OnePoint.continuous_map (continuous_fst.comp continuous_subtype_val)
  apply hasBasis_coclosedCompact.tendsto_right_iff.mpr
  intro K hK
  exact (scaled_projection_compact_preimage c s hs hc K hK.2).compl_mem_coclosedCompact_of_isClosed
    (hK.1.preimage (continuous_fst.comp continuous_subtype_val))

theorem compactEllipticProjection_surj (c s : ℝ) : Function.Surjective (compactEllipticProjection c s) := by
  intro x
  induction x using OnePoint.rec with
  | infty => exact ⟨OnePoint.infty,rfl⟩
  | coe x =>
      exact ⟨((⟨(x,root (scaledQ c s x)),root_sq _⟩ : Scaled c s) : OnePoint (Scaled c s)),rfl⟩

theorem compactEllipticProjection_infty (c s : ℝ) :
    (compactEllipticProjection c s) ⁻¹' {OnePoint.infty}={OnePoint.infty} := by
  ext p
  induction p using OnePoint.rec <;> simp [compactEllipticProjection]

def compactBranchSet (c s : ℝ) : Set (OnePoint ℂ) :=
  (↑) '' branchValues c s ∪ {OnePoint.infty}

theorem compactBranchSet_four (c s : ℝ) (hs : s≠0) : (compactBranchSet c s).ncard=4 := by
  have h1 : OnePoint.infty∉((↑) '' branchValues c s : Set (OnePoint ℂ)) := by simp
  have hf : (branchValues c s).Finite := by simp [branchValues]
  rw [compactBranchSet,union_comm,← insert_eq, ncard_insert_of_not_mem h1 (hf.image _)]
  rw [ncard_image_of_injective _ OnePoint.coe_injective,branchValues_three c s hs]

#print axioms compactEllipticProjection_cont
#print axioms compactEllipticProjection_surj
#print axioms compactEllipticProjection_infty
#print axioms compactBranchSet_four
end ThomasYauInner
