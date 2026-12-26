import K3JointDerivativeSplit
import K3ChartLocalInvariance
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def annularLiftDomain (c r R l u : ℝ) : Set (ℝ × ℂ) :=
  {p | p.1∈Ioo l u ∧ r<‖p.2‖ ∧ ‖p.2‖<R ∧ p∈annulusJointDomain c R}

def annularLiftVelocity (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (V : ℝ × P→P) (p : ℝ × ℂ) : ℂ := (V (p.1,jointCutoffGraph c r R a b hc G p)).1/(2*p.2)

theorem annularLiftDomain_open (c r R l u : ℝ) : IsOpen (annularLiftDomain c r R l u) :=
  (isOpen_Ioo.preimage continuous_fst).inter
    ((isOpen_lt continuous_const continuous_snd.norm).inter
      ((isOpen_lt continuous_snd.norm continuous_const).inter (annulusJointDomain_open c R)))

theorem annularLiftVelocity_smooth (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V) :
    ContDiffOn ℝ ∞ (annularLiftVelocity c r R a b hc G V) (annularLiftDomain c r R l u) := by
  let D := annularLiftDomain c r R l u
  have hG' : ContDiffOn ℝ ∞ (jointCutoffGraph c r R a b hc G) D :=
    (jointCutoffGraph_smooth c r R a b hc hG).mono (fun _ hp=>hp.2.2.2)
  have hV' := contDiff_fst.comp_contDiffOn (hV.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hG'))
  have hden : ContDiff ℝ ∞ (fun p : ℝ × ℂ=>(2:ℂ)*p.2) := contDiff_const.mul contDiff_snd
  have hdeninv : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>(2*p.2)⁻¹) D :=
    hden.contDiffOn.inv (fun p hp=>mul_ne_zero (by norm_num) hp.2.2.2.2.1.1)
  exact (hV'.mul hdeninv).congr (fun p hp=>by simp [annularLiftVelocity,div_eq_mul_inv])

theorem annularLiftTransport (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (p : ℝ × ℂ) (hp : p∈annularLiftDomain c r R l u) :
    fderiv ℝ (jointCutoffGraph c r R a b hc G) p
      (1,annularLiftVelocity c r R a b hc G (spatialHamiltonianField H) p)=
        spatialHamiltonianField H (p.1,jointCutoffGraph c r R a b hc G p) := by
  let hs : p.1≠0 := hp.2.2.2.1
  have hp' : p.1∈Icc l u := Ioo_subset_Icc_self hp.1
  obtain ⟨v,hv⟩ := actual_annular_normal_velocity c r R a b l u hc hG hl hra hab hsub hInj H hH hpres
    p.1 hp' p.2 ⟨hp.2.1,hp.2.2.1⟩
  have hw : p.2≠0 := hp.2.2.2.2.1.1
  have heq : jointCutoffGraph c r R a b hc G p=normalizedGraph c p.1 r R a b hc hs G p.2 :=
    jointCutoffGraph_value c r R a b hc G p.1 hs p.2
  have he : annularLiftVelocity c r R a b hc G (spatialHamiltonianField H) p=v := by
    have h1 := congrArg Prod.fst hv
    change (spatialHamiltonianField H (p.1,normalizedGraph c p.1 r R a b hc hs G p.2)).1-0=2*p.2*v at h1
    simp only [sub_zero] at h1
    unfold annularLiftVelocity
    rw [heq,h1,mul_comm (2*p.2),mul_div_cancel_right₀ _ (mul_ne_zero (by norm_num) hw)]
  change fderiv ℝ (jointCutoffGraph c r R a b hc G) (p.1,p.2) (1,annularLiftVelocity c r R a b hc G (spatialHamiltonianField H) p)=_
  rw [he,jointCutoffGraph_fderiv c r R a b hc hG p.1 hs p.2 v hp.2.2.2.2.1 hp.2.2.2.2.2,heq]
  exact (add_comm _ _).trans (eq_add_of_sub_eq hv).symm

theorem actualAnnulusFlow_local (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (t : ℝ) (w : ℂ) (ht : (t,w)∈annularLiftDomain c r R l u) :
    ∃ f : ℝ→ℂ, f t=w ∧ ∀ᶠ s in 𝓝 t, (s,f s)∈annularLiftDomain c r R l u ∧
      globalFieldFlow (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
        (spatialHamiltonianField_compact H hk) t (jointCutoffGraph c r R a b hc G (t,w)) s=
          jointCutoffGraph c r R a b hc G (s,f s) :=
  chartLocalInvariance _ (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hk)
    _ _ _ (annularLiftDomain_open c r R l u)
    ((jointCutoffGraph_smooth c r R a b hc hG).mono (fun _ hp=>hp.2.2.2))
    (annularLiftVelocity_smooth c r R a b l u hc hG _ (spatialHamiltonianField_smooth H hH))
    (annularLiftTransport c r R a b l u hc hG hl hra hab hsub hInj H hH hpres) t w ht

#print axioms actualAnnulusFlow_local
end ThomasYauPrimitive
