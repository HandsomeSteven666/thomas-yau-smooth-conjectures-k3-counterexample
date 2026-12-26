import K3FlowHomeomorphism
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def projectedHamiltonianSupport (H : ℝ × P→ℝ) : Set P := Prod.snd '' tsupport H

theorem projectedHamiltonianSupport_compact (H : ℝ × P→ℝ) (hK : HasCompactSupport H) :
    IsCompact (projectedHamiltonianSupport H) := hK.image continuous_snd

theorem projectedHamiltonianSupport_sub (H : ℝ × P→ℝ) (U : Set P)
    (hU : tsupport H⊆Prod.snd ⁻¹' U) : projectedHamiltonianSupport H⊆U := by
  rintro x ⟨p,hp,rfl⟩; exact hU hp

theorem HamiltonianFlow_fixed_off_projectedSupport (H : ℝ × P→ℝ)
    (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H) (t s : ℝ) (x : P)
    (hx : x∉projectedHamiltonianSupport H) :
    globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s x=x := by
  have hzero : ∀ u, spatialHamiltonianField H (u,x)=0 := by
    intro u
    by_contra h
    exact hx ⟨(u,x),spatialHamiltonianField_support H (subset_closure h),rfl⟩
  exact congrFun (globalFieldFlow_stationary _ (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t x hzero) s

theorem HamiltonianFlow_preserves_region (H : ℝ × P→ℝ)
    (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H) (t s : ℝ) (U : Set P)
    (hU : tsupport H⊆Prod.snd ⁻¹' U) :
    let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s
    ∀ x, F x∈U ↔ x∈U := by
  dsimp only
  let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s
  have hfix : ∀ x∉U, F x=x := fun x hx=>HamiltonianFlow_fixed_off_projectedSupport H hH hK t s x
    (fun h=>hx (projectedHamiltonianSupport_sub H U hU h))
  intro x
  constructor
  · intro hx
    by_contra hn
    exact hn (hfix x hn ▸ hx)
  · intro hx
    by_contra hn
    have heq : F x=x := F.injective (hfix (F x) hn)
    exact hn (heq.symm ▸ hx)

#print axioms HamiltonianFlow_fixed_off_projectedSupport
#print axioms HamiltonianFlow_preserves_region
end ThomasYauPrimitive
