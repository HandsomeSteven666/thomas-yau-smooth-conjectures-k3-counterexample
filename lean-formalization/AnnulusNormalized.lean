import AnnulusError
open scoped Topology ContDiff
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def normalizedAnnulus (c s : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) (z : ℂ) (w : ℂ) : ℝ :=
  annulusPrimitive c s hc hs G w-annulusPrimitive c s hc hs G z

theorem normalizedAnnulus_deriv (c s : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (z w : ℂ) (hw : w∈annulusGood c s) :
    HasFDerivAt (normalizedAnnulus c s hc hs G z)
      (Complex.reCLM.comp (annulusCoeff c s w • (1 : ℂ→L[ℝ]ℂ))) w :=
  (annulusPrimitive_deriv c s hc hs hG w hw).sub_const _

theorem normalizedAnnulus_smooth (c s : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (z : ℂ) :
    ContDiffOn ℝ ∞ (normalizedAnnulus c s hc hs G z) (annulusGood c s) :=
  (annulusPrimitive_smooth c s hc hs hG).sub contDiffOn_const

theorem annulusPath_bound (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (z : ℂ) (p p' : ℝ→ℂ) (R M : ℝ) (hR : 0≤R)
    (hp : ∀ t∈Icc (0:ℝ) 1, HasDerivAt p (p' t) t)
    (hpath : ∀ t∈Icc (0:ℝ) 1, p t≠0 ∧ ‖(s:ℂ)^2/(p t)^2‖≤1/4 ∧
      ‖p t‖≤R ∧ ‖p' t‖≤M) :
    ‖normalizedAnnulus c s hc.1 hs G z (p 1)-normalizedAnnulus c s hc.1 hs G z (p 0)‖ ≤
      4*R^2*s^2*M := by
  have hc' : c∈Icc (0:ℝ) 1 := ⟨hc.1.le,hc.2.le⟩
  have hderiv (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
      HasDerivAt (fun t => normalizedAnnulus c s hc.1 hs G z (p t))
        (annulusCoeff c s (p t)*(p' t)).re t := by
    obtain ⟨hn,hsmall,_,_⟩ := hpath t ht
    have hgood := annulusGood_small c s hc' (p t) hn hsmall
    have h := (normalizedAnnulus_deriv c s hc.1 hs hG z (p t) hgood).comp_hasDerivAt t (hp t ht)
    exact h
  apply norm_image_sub_le_of_norm_deriv_le_segment_01'
      (fun t ht => (hderiv t ht).hasDerivWithinAt)
  intro t ht
  obtain ⟨hn,hsmall,hpos,hspeed⟩ := hpath t (Ico_subset_Icc_self ht)
  rw [Real.norm_eq_abs]
  calc
    _ ≤ ‖annulusCoeff c s (p t)*p' t‖ := Complex.abs_re_le_norm _
    _ = ‖annulusCoeff c s (p t)‖*‖p' t‖ := norm_mul _ _
    _ ≤ (4*‖p t‖^2*s^2)*M :=
      mul_le_mul (annulusCoeff_error c s hc' (p t) hn hsmall) hspeed (norm_nonneg _) (by positivity)
    _ ≤ _ := by
      have hM : 0≤M := (norm_nonneg _).trans hspeed
      have hsq : ‖p t‖^2≤R^2 := by nlinarith [norm_nonneg (p t),mul_nonneg (sub_nonneg.mpr hpos) (norm_nonneg (p t))]
      gcongr

#print axioms normalizedAnnulus_deriv
#print axioms normalizedAnnulus_smooth
#print axioms annulusPath_bound
end ThomasYauPrimitive
