import K3DbarRadialFTC
noncomputable section
open scoped ContDiff Topology Interval ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory
namespace ThomasYauDeform

theorem polarInnerD_cont_r (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) :
    Continuous (polarInnerD f t) := by
  let q : ℝ→ℂ×ℝ := fun r=>(t,r)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  change Continuous ((fun y : ℂ×ℝ=>polarInnerD f y.1 y.2) ∘ q)
  exact (polarInnerD_cont f hf).comp hq

theorem polar_primitive_dbar_eval (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (R : ℝ) (hR : 0<R)
    (hzero : ∀ θ, f (polarPoint t R θ)=0) :
    dbarEval (fderiv ℝ (polarPrimitive f R) t)=(↑(2*Real.pi*f t):ℂ) := by
  rw [(polarPrimitive_deriv f hf R t).fderiv]
  unfold polarPrimitiveD
  rw [dbarEval_integral (polarInnerD f t) _ _ ((polarInnerD_cont_r f hf t).intervalIntegrable _ _)]
  have he : (∫ r in (0:ℝ)..R, dbarEval (polarInnerD f t r))=
      ∫ r in (0:ℝ)..R, -(↑(∫ θ in (-Real.pi)..Real.pi,polarRadialD f t r θ):ℂ) := by
    apply intervalIntegral.integral_congr_ae
    rw [uIoc_of_le hR.le]
    exact Filter.Eventually.of_forall (fun r hr=>inner_dbar_eval f hf t r hr.1.ne')
  rw [he,intervalIntegral.integral_neg,intervalIntegral.integral_ofReal,polarAverage_outer_FTC f hf t R]
  have hz : polarAverage f t R=0 := by simp [polarAverage,hzero]
  have h0 : polarAverage f t 0=2*Real.pi*f t := by
    have hp (θ : ℝ) : f (polarPoint t 0 θ)=f t := by simp [polarPoint]
    unfold polarAverage
    simp_rw [hp]
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  rw [hz,h0]
  push_cast
  ring

-- This exact general solver applies to the original chosen smooth bump,
-- not an assumed radial substitute.
theorem actual_rho_outer_zero (t : ℂ) (R : ℝ) (hR : ‖t‖+1≤R) (θ : ℝ) :
    rho (polarPoint t R θ)=0 := by
  have hRp : 0≤R := by linarith [norm_nonneg t]
  have hn : ‖(R:ℂ)*polarUnit θ‖=R := by
    rw [norm_mul,polarUnit_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hRp]
  have htri : ‖(R:ℂ)*polarUnit θ‖≤‖t‖+‖polarPoint t R θ‖ := by
    have he : (R:ℂ)*polarUnit θ=t-(polarPoint t R θ) := by simp [polarPoint]
    rw [he]
    exact norm_sub_le _ _
  exact rho_zero_of_norm _ (by linarith)

theorem actual_rho_dbar (t : ℂ) (R : ℝ) (hR : ‖t‖+1≤R) :
    dbarEval (fderiv ℝ (polarPrimitive rho R) t)=(↑(2*Real.pi*rho t):ℂ) :=
  polar_primitive_dbar_eval rho rho_smooth t R (by linarith [norm_nonneg t])
    (actual_rho_outer_zero t R hR)

#print axioms polar_primitive_dbar_eval
#print axioms actual_rho_dbar
end ThomasYauDeform
