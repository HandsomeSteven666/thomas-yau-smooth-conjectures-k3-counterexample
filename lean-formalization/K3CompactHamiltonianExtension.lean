import K3JointReplacementCompact
open scoped Topology ContDiff Manifold
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

-- A compactly supported ambient extension with actual support contained
-- in an arbitrary chosen open Darboux coordinate region.
theorem smooth_compact_prescribed_extension (A U : Set (ℝ × P)) (F : ℝ × P → ℝ)
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A⊆U)
    (hloc : ∀ p : ℝ × P, ∃ V ∈ 𝓝 p, ∃ g : ℝ × P → ℝ,
      ContDiffOn ℝ ∞ g V ∧ ∀ q∈V, q∈A → g q=F q) :
    ∃ H : ℝ × P → ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
      tsupport H⊆U ∧ ∀ q∈A, H q=F q := by
  obtain ⟨H,hH,hv⟩ := smooth_prescribed_extension A F hloc
  obtain ⟨K,hK,hAK,hKU⟩ := exists_compact_between hA hU hAU
  obtain ⟨χ,hχ,hzero,_⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ,ℝ × P) hA.isClosed hAK
  have hχs : ContDiff ℝ ∞ (χ : ℝ × P→ℝ) := χ.contMDiff.contDiff
  let G : ℝ × P→ℝ := fun q=>χ q*H q
  have hsup : tsupport G⊆K := by
    apply closure_minimal _ hK.isClosed
    intro q hq
    by_contra hn
    exact hq (by simp [G,hzero q hn])
  refine ⟨G,hχs.mul hH,hK.of_isClosed_subset isClosed_closure hsup,hsup.trans hKU,?_⟩
  intro q hq
  have h1 := hχ.self_of_nhdsSet q hq
  simp [G,h1,hv q hq]

#print axioms smooth_compact_prescribed_extension
end ThomasYauPrimitive
