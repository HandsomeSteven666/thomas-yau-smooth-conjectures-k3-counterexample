import K3ModelAmbientFlow
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

theorem actualK3Flow_fixed_exterior_chart (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (B t s : ℝ)
    (hstatic : ∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0)
    (z : e.target) (hz : B<‖z.val.1‖) :
    actualK3Flow e he H hH hK hU t s (actualDarbouxEmbed e he z)=actualDarbouxEmbed e he z := by
  rw [actualK3Flow_on_chart e he H hH hK hU t s z]
  have h := congrFun (globalFieldFlow_stationary _ (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hK) t z.val (fun u=>hstatic u z.val hz)) s
  congr 1
  exact Subtype.ext h

theorem actualK3Flow_chartImage (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) (A B : Set P)
    (hA : A⊆e.target) (_hB : B⊆e.target)
    (hmap : globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s '' A=B) :
    actualK3Flow e he H hH hK hU t s '' chartImage e he A=chartImage e he B := by
  let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s
  ext m
  constructor
  · rintro ⟨y,⟨z,hz,rfl⟩,rfl⟩
    rw [actualK3Flow_on_chart e he H hH hK hU t s z]
    have h : F z.val∈B := hmap ▸ ⟨z.val,hz,rfl⟩
    exact (chartImage_membership e he B _).mpr h
  · rintro ⟨z,hz,rfl⟩
    have h : z.val∈F '' A := hmap.symm ▸ hz
    obtain ⟨w,hw,heq⟩ := h
    let w' : e.target := ⟨w,hA hw⟩
    refine ⟨actualDarbouxEmbed e he w', (chartImage_membership e he A w').mpr hw,?_⟩
    rw [actualK3Flow_on_chart e he H hH hK hU t s w']
    congr 1
    exact Subtype.ext heq

theorem actualK3Flow_fixed_cap (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (R B t s : ℝ) (hBR : B<R^2)
    (hstatic : ∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0) :
    EqOn (actualK3Flow e he H hH hK hU t s) id (actualCuspFiber 1 \ cutOpen e he R) := by
  intro m hm
  by_cases hc : m∈Set.range (actualDarbouxEmbed e he)
  · obtain ⟨z,rfl⟩ := hc
    have hR : R^2≤‖z.val.1‖ := by
      apply le_of_not_gt
      intro hn
      exact hm.2 ((chartImage_membership e he _ z).mpr hn)
    exact actualK3Flow_fixed_exterior_chart e he H hH hK hU B t s hstatic z (hBR.trans_le hR)
  · exact actualK3Flow_off_chart e he H hH hK hU t s m hc

theorem actualK3Flow_globalReplacement (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (c r R a b B t s : ℝ) (hc : 0<c)
    (ht : t≠0) (hs : s≠0) (G : Curve c→ℝ) (hBR : B<R^2)
    (hstatic : ∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0)
    (hA : replacementSet c t r R a b hc ht G⊆e.target)
    (hB : replacementSet c s r R a b hc hs G⊆e.target)
    (hmap : globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s '' replacementSet c t r R a b hc ht G =
      replacementSet c s r R a b hc hs G) :
    actualK3Flow e he H hH hK hU t s '' globalReplacement e he c t r R a b hc ht G =
      globalReplacement e he c s r R a b hc hs G := by
  unfold globalReplacement
  rw [image_union,actualK3Flow_chartImage e he H hH hK hU t s _ _ hA hB hmap]
  have hfix := actualK3Flow_fixed_cap e he H hH hK hU R B t s hBR hstatic
  rw [hfix.image_eq,Set.image_id]

#print axioms actualK3Flow_globalReplacement
end ThomasYauPrimitive
