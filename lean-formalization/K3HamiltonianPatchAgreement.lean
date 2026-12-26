import K3NormalizedHamiltonian
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem normalizedInnerHam_agrees_on_chart {c : ℝ} (R : ℝ) (hc : 0<c)
    (G : Curve c→ℝ) (C : PrimitiveChart c) (s : ℝ) (hs : s≠0)
    (p : P) (u : C.source) (hu : ambientUnscaleLinear s p=u.val.val) :
    normalizedInnerHam R hc G C (s,p)=
      -scaleFluxPotential s G u.val+annulusFluxAt c s hc hs G (R:ℂ) := by
  unfold normalizedInnerHam jointInnerHamiltonian referenceFlux innerHamiltonianExt scaleAmbientCoord
  rw [dif_pos hs,hu,C.coord_eq u,scaleFluxInChart_actual s G C (C.chart u),
    C.chart.symm_apply_apply]

theorem normalizedInnerHam_agrees_between_charts {c : ℝ} (R : ℝ) (hc : 0<c)
    (G : Curve c→ℝ) (C D : PrimitiveChart c) (s : ℝ) (hs : s≠0)
    (p : P) (u : C.source) (v : D.source)
    (hu : ambientUnscaleLinear s p=u.val.val) (hv : ambientUnscaleLinear s p=v.val.val) :
    normalizedInnerHam R hc G C (s,p)=normalizedInnerHam R hc G D (s,p) := by
  rw [normalizedInnerHam_agrees_on_chart R hc G C s hs p u hu,
      normalizedInnerHam_agrees_on_chart R hc G D s hs p v hv]
  rw [show u.val=v.val from Subtype.ext (hu.symm.trans hv)]

-- The actual annular Hamiltonian is zero on the exterior collar, not merely
-- constant up to an unspecified additive normalization.
theorem jointAnnulusHam_zero_on_outer (c R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (s : ℝ) (hs : s≠0) (w : ℂ) (p : P)
    (hp : b<Complex.normSq (localAnnulusRoot w p.1)) (hab : a<b) :
    jointAnnulusHam c R a b hc G w (s,p)=0 := by
  unfold jointAnnulusHam jointFlux
  rw [dif_pos hs,cutoffFluxPotential]
  have hχ : radialChi a b (localAnnulusRoot w p.1)=0 := (radialChi_outer a b hab (localAnnulusRoot w p.1) hp).self_of_nhds
  simp [hχ]

theorem inner_annulus_normalization_agrees (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (C : PrimitiveChart c) (u : C.source) (w : ℂ) (hw : w≠0)
    (hab : a<b) (hχ : Complex.normSq w<a)
    (hu : ambientUnscaleLinear s (normalizedGraph c s r R a b hc hs G w)=u.val.val)
    (he : u.val=annulusUnscaled c s hc hs w) :
    normalizedInnerHam R hc G C (s,normalizedGraph c s r R a b hc hs G w)=
      jointAnnulusHam c R a b hc G w (s,normalizedGraph c s r R a b hc hs G w) := by
  rw [normalizedInnerHam_agrees_on_chart R hc G C s hs _ u hu,he,
    jointAnnulusHam_value c R a b hc G s hs r w hw,cutoffFluxPotential]
  have h : radialChi a b w=1 := (radialChi_inner a b hab w hχ).self_of_nhds
  rw [h,one_mul]
  unfold annulusFluxAt
  ring

#print axioms inner_annulus_normalization_agrees
#print axioms normalizedInnerHam_agrees_on_chart
#print axioms normalizedInnerHam_agrees_between_charts
#print axioms jointAnnulusHam_zero_on_outer
end ThomasYauPrimitive
