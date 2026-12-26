import AnnulusPathsBound
open scoped Topology ContDiff
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

theorem cutoff_coeff_product {f chi : ℂ→ℝ} (w a : ℂ)
    (hf : HasFDerivAt f (Complex.reCLM.comp (a • (1 : ℂ→L[ℝ]ℂ))) w)
    (hchi : DifferentiableAt ℝ chi w) :
    realFormCoeff (fderiv ℝ (fun v => chi v*f v) w)=
      (chi w:ℂ)*a+(f w:ℂ)*realFormCoeff (fderiv ℝ chi w) := by
  symm
  apply realFormCoeff_unique
  intro v
  rw [(hchi.hasFDerivAt.mul hf).fderiv]
  change (((chi w:ℂ)*a+(f w:ℂ)*realFormCoeff (fderiv ℝ chi w))*v).re=
    chi w*(a*v).re+f w*(fderiv ℝ chi w v)
  have hre (r : ℝ) (z : ℂ) : ((r:ℂ)*z).re=r*z.re := by simp [Complex.mul_re]
  rw [add_mul,mul_assoc,mul_assoc,Complex.add_re,hre,hre,realFormCoeff_apply]

theorem cutoff_error (c s r R a b M : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hsmall : s^2≤r^2/4)
    (w : ℂ) (hwlo : r≤‖w‖) (hwhi : ‖w‖≤R)
    (hM : ‖realFormCoeff (fderiv ℝ (radialChi a b) w)‖≤M) :
    ‖cutoffY (normalizedAnnulus c s hc.1 hs G (R:ℂ)) (radialChi a b) w-w^3‖≤
      ((4*R^2+4*R^3*(1+Real.pi)*M)/(2*r))*s^2 := by
  let F := normalizedAnnulus c s hc.1 hs G (R:ℂ)
  let chi := radialChi a b
  have hR : 0≤R := (hr.le.trans hwlo).trans hwhi
  have hM0 : 0≤M := (norm_nonneg _).trans hM
  obtain ⟨hn,hsm⟩ := ratio_small_of_radius s r hr hsmall w hwlo
  have hgood := annulusGood_small c s ⟨hc.1.le,hc.2.le⟩ w hn hsm
  have hD := normalizedAnnulus_deriv c s hc.1 hs hG (R:ℂ) w hgood
  have hchi : DifferentiableAt ℝ chi w := (radialChi_smooth a b).differentiable (by simp) w
  have hcoeff := cutoff_coeff_product w (annulusCoeff c s w) hD hchi
  have hcoeff0 := annulusCoeff_error c s ⟨hc.1.le,hc.2.le⟩ w hn hsm
  have hF := normalizedAnnulus_bound c s r R hc hs hG hr hsmall w hwlo hwhi
  have hchi0 : ‖chi w‖≤1 := by
    dsimp [chi,radialChi]
    rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hsq : ‖w‖^2≤R^2 := by
    nlinarith [norm_nonneg w,mul_nonneg (sub_nonneg.mpr hwhi) (norm_nonneg w)]
  have hcB : ‖annulusCoeff c s w‖≤4*R^2*s^2 := hcoeff0.trans (by gcongr)
  have hN : ‖realFormCoeff (fderiv ℝ (fun v => chi v*F v) w)‖ ≤
      (4*R^2+4*R^3*(1+Real.pi)*M)*s^2 := by
    rw [hcoeff]
    calc
      _ ≤ ‖(chi w:ℂ)*annulusCoeff c s w‖+‖(F w:ℂ)*realFormCoeff (fderiv ℝ chi w)‖ := norm_add_le _ _
      _ ≤ 1*(4*R^2*s^2)+(4*R^3*s^2*(1+Real.pi))*M := by
        simp only [norm_mul,Complex.norm_real]
        exact add_le_add (mul_le_mul hchi0 hcB (norm_nonneg _) (by norm_num))
          (mul_le_mul hF hM (norm_nonneg _) (by positivity))
      _ = _ := by ring
  change ‖cutoffY F chi w-w^3‖≤_
  rw [cutoffY,add_sub_cancel_left,norm_div,norm_mul,Complex.norm_ofNat]
  calc
    _ ≤ ((4*R^2+4*R^3*(1+Real.pi)*M)*s^2)/(2*r) :=
      div_le_div_of_nonneg_right hN (by positivity) |>.trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
    _ = _ := by ring
#print axioms cutoff_coeff_product
#print axioms cutoff_error
end ThomasYauPrimitive
