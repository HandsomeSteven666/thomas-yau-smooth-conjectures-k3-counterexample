import K3PrimitiveChartSmooth
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths
noncomputable section
namespace ThomasYauPrimitive

def annulusJointDomain (c R : ℝ) : Set (ℝ × ℂ) :=
  {p | p.1≠0 ∧ p.2∈annulusGood c p.1 ∧ (R:ℂ)∈annulusGood c p.1}

theorem annulusJoint_rescale_smooth (c R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => p.2/(p.1:ℂ)) (annulusJointDomain c R) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hnum : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>p.2) (annulusJointDomain c R) := contDiff_snd.contDiffOn
  simpa only [div_eq_mul_inv] using hnum.mul (hs.contDiffOn.inv (fun p hp => by exact_mod_cast hp.1))

theorem annulusJoint_reference_rescale_smooth (c R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => (R:ℂ)/(p.1:ℂ)) (annulusJointDomain c R) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hnum : ContDiffOn ℝ ∞ (fun _ : ℝ × ℂ=>(R:ℂ)) (annulusJointDomain c R) := contDiffOn_const
  simpa only [div_eq_mul_inv] using hnum.mul (hs.contDiffOn.inv (fun p hp => by exact_mod_cast hp.1))

theorem annulusJointY_smooth (c R : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => annulusY c p.1 p.2) (annulusJointDomain c R) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h := (hs.pow 3).contDiffOn.mul ((annulusY_smooth c 1).comp
    (annulusJoint_rescale_smooth c R) (fun p hp=>annulusGood_rescale c p.1 hp.1 p.2 hp.2.1))
  apply h.congr
  intro p hp
  change annulusY c p.1 p.2=(p.1:ℂ)^3*annulusY c 1 (p.2/(p.1:ℂ))
  rw [annulusY_rescale c p.1 hp.1 p.2 hp.2.1.1]
  have hn : (p.1:ℂ)≠0 := by exact_mod_cast hp.1
  field_simp [hn]

theorem unscaledG_annulus1_smooth (c : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (fun w => G (annulusUnscaled c 1 hc one_ne_zero w)) (annulusGood c 1) := by
  have hC : ContDiff ℝ ∞ (fun w : ℂ => (((2:ℂ)/5)*w^5).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 5))
  apply ((annulusPrimitive_smooth c 1 hc one_ne_zero hG).add hC.contDiffOn).congr
  intro w hw
  simp [annulusPrimitive]

theorem unscaledG_joint_smooth (c R : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => G (annulusUnscaled c 1 hc one_ne_zero (p.2/(p.1:ℂ)))) (annulusJointDomain c R) :=
  (unscaledG_annulus1_smooth c hc hG).comp (annulusJoint_rescale_smooth c R)
    (fun p hp=>annulusGood_rescale c p.1 hp.1 p.2 hp.2.1)

theorem unscaledG_joint_ref_smooth (c R : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => G (annulusUnscaled c 1 hc one_ne_zero ((R:ℂ)/(p.1:ℂ)))) (annulusJointDomain c R) :=
  (unscaledG_annulus1_smooth c hc hG).comp (annulusJoint_reference_rescale_smooth c R)
    (fun p hp=>annulusGood_rescale c p.1 hp.1 (R:ℂ) hp.2.2)

theorem normalizedAnnulusTime_joint_smooth (c R : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => normalizedAnnulusTime c hc G (R:ℂ) p.2 p.1) (annulusJointDomain c R) := by
  have hC : ContDiff ℝ ∞ (fun w : ℂ => (((2:ℂ)/5)*w^5).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 5))
  have h := ((contDiff_fst.pow 5).contDiffOn.mul (unscaledG_joint_smooth c R hc hG)).sub
    (hC.comp contDiff_snd).contDiffOn
  have hR := ((contDiff_fst.pow 5).contDiffOn.mul (unscaledG_joint_ref_smooth c R hc hG)).sub
    (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℂ => (((2:ℂ)/5)*(R:ℂ)^5).re) _)
  apply (h.sub hR).congr
  intro p hp
  unfold normalizedAnnulusTime annulusTimePrimitive
  rw [dif_pos hp.1,dif_pos hp.1,annulusPrimitive,annulusPrimitive,
    annulusUnscaled_rescale c p.1 hc hp.1 p.2 hp.2.1.1,annulusUnscaled_rescale c p.1 hc hp.1 (R:ℂ) hp.2.2.1]
  rfl

theorem radialChiCoeff_smooth (a b : ℝ) : ContDiff ℝ ∞ (radialChiCoeff a b) := by
  rw [←contDiffOn_univ]
  exact realFormCoeff_smooth ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp
    (radialChi_smooth a b).contDiffOn).2

theorem cutoffTimeY_joint_smooth (c r R a b : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>cutoffTimeY c r R a b hc G p.2 p.1) (annulusJointDomain c R) := by
  have hχ : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (radialChi a b p.2:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((radialChi_smooth a b).comp contDiff_snd)
  have hY := annulusJointY_smooth c R
  have hf := Complex.ofRealCLM.contDiff.comp_contDiffOn (normalizedAnnulusTime_joint_smooth c R hc hG)
  have hD : ContDiff ℝ ∞ (fun p : ℝ × ℂ=>radialChiCoeff a b p.2) := (radialChiCoeff_smooth a b).comp contDiff_snd
  have hd : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (2:ℂ)*p.2) := contDiff_const.mul contDiff_snd
  have hnum := hf.mul hD.contDiffOn
  have hinv : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => ((2:ℂ)*p.2)⁻¹) (annulusJointDomain c R) :=
    hd.contDiffOn.inv (fun p hp=>mul_ne_zero (by norm_num) hp.2.1.1)
  have h := ((contDiff_snd.pow 3).contDiffOn.add (hχ.contDiffOn.mul
    (hY.sub (contDiff_snd.pow 3).contDiffOn))).add (hnum.mul hinv)
  apply h.congr
  intro p hp
  rw [cutoffTimeY,dif_pos hp.1,normalizedCutoff_explicit c p.1 r R a b hc hp.1 hG p.2 hp.2.1]
  dsimp only [Function.comp_apply,Complex.ofRealCLM_apply]
  unfold normalizedAnnulusTime annulusTimePrimitive normalizedAnnulus
  rw [dif_pos hp.1,dif_pos hp.1,div_eq_mul_inv]

theorem cutoffJointGraph_smooth (c r R a b : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>(p.2^2,cutoffTimeY c r R a b hc G p.2 p.1)) (annulusJointDomain c R) :=
  (contDiff_snd.pow 2).contDiffOn.prodMk (cutoffTimeY_joint_smooth c r R a b hc hG)

#print axioms annulusJointY_smooth
#print axioms normalizedAnnulusTime_joint_smooth
#print axioms cutoffJointGraph_smooth
end ThomasYauPrimitive
