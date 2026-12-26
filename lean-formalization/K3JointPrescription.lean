import K3JointAnnularEmbedding
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def innerPrescription (c R : ℝ) (hc : 0<c) (G : Curve c→ℝ) (s : ℝ) (hs : s≠0)
    (p : Scaled c s) : ℝ :=
  -scaleFluxPotential s G (unscaleActual c s hs p)+annulusFluxAt c s hc hs G (R:ℂ)

theorem jointAnnulus_as_scaled (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hab : a<b) (w : ℂ)
    (hw : w∈annulusGood c s) (ha : Complex.normSq w<a) :
    normalizedGraph c s r R a b hc hs G w=(annulusLift c s hc w).val ∧
      innerPrescription c R hc G s hs (annulusLift c s hc w)=
        -cutoffFluxPotential c s R a b hc hs G w := by
  constructor
  · unfold normalizedGraph annulusLift
    rw [dif_pos hw.1,normalizedCutoff_inner c s r R a b hc hs hG hab w hw ha]
  · unfold innerPrescription cutoffFluxPotential annulusFluxAt annulusUnscaled
    have hχ := (radialChi_inner a b hab w ha).self_of_nhds
    rw [hχ,one_mul]
    ring

def annularPrescription (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (p : ℝ × P) : ℝ := by
  classical
  exact if h : p∈jointAnnularPiece c r R a b l u hc G then
    -jointFlux c R a b hc G (Classical.choose h)
    else 0

theorem annularPrescription_value (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (hInj : Set.InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (z : Icc l u ×ˢ fixedAnnulus r R) :
    annularPrescription c r R a b l u hc G (jointNormalizedGraph c r R a b hc G z.val)=
      -jointFlux c R a b hc G z.val := by
  have h : jointNormalizedGraph c r R a b hc G z.val∈jointAnnularPiece c r R a b l u hc G :=
    ⟨z.val,z.property,rfl⟩
  unfold annularPrescription
  rw [dif_pos h, hInj (Classical.choose_spec h).1 z.property (Classical.choose_spec h).2]

def replacementPrescription (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (p : ℝ × P) : ℝ := by
  classical
  exact if h : p∈jointInnerPiece c r l u then
    if hs : p.1≠0 then innerPrescription c R hc G p.1 hs ⟨p.2,h.2.2⟩ else 0
  else annularPrescription c r R a b l u hc G p

theorem replacementPrescription_inner (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (p : ℝ × P) (hp : p∈jointInnerPiece c r l u) (hs : p.1≠0) :
    replacementPrescription c r R a b l u hc G p =
      innerPrescription c R hc G p.1 hs ⟨p.2,hp.2.2⟩ := by
  unfold replacementPrescription
  rw [dif_pos hp,dif_pos hs]

theorem replacementPrescription_annulus (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : Set.InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (z : Icc l u ×ˢ fixedAnnulus r R) :
    replacementPrescription c r R a b l u hc G (jointNormalizedGraph c r R a b hc G z.val)=
      -jointFlux c R a b hc G z.val := by
  let p := jointNormalizedGraph c r R a b hc G z.val
  have hs : z.val.1≠0 := (hl.trans_le z.property.1.1).ne'
  by_cases hp : p∈jointInnerPiece c r l u
  · have hnorm : Complex.normSq z.val.2<a := by
      rw [normSq_square_norm]
      exact hp.2.1.trans_lt hra
    obtain ⟨he,hv⟩ := jointAnnulus_as_scaled c z.val.1 r R a b hc hs hG hab z.val.2
      (hsub z.val.1 z.property.1 z.property.2) hnorm
    rw [replacementPrescription_inner c r R a b l u hc G p hp hs]
    change innerPrescription c R hc G z.val.1 hs ⟨p.2,hp.2.2⟩ =
      -jointFlux c R a b hc G z.val
    have he' : (⟨p.2,hp.2.2⟩ : Scaled c z.val.1)=annulusLift c z.val.1 hc z.val.2 := by
      apply Subtype.ext
      change (z.val.2^2,cutoffTimeY c r R a b hc G z.val.2 z.val.1)=_
      rw [cutoffTimeY,dif_pos hs]
      exact he
    rw [he',hv,jointFlux,dif_pos hs]
  · unfold replacementPrescription
    rw [dif_neg hp,annularPrescription_value c r R a b l u hc G hInj z]

#print axioms jointAnnulus_as_scaled
#print axioms replacementPrescription_inner
#print axioms replacementPrescription_annulus
end ThomasYauPrimitive
