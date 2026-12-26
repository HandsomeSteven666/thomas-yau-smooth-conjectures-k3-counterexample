import AnnulusLagrangian
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

theorem root_re_nonneg (z : ℂ) : 0 ≤ (root z).re := by
  by_cases hz : z=0
  · subst z
    simp [root,Complex.zero_cpow]
  unfold root
  rw [Complex.cpow_def_of_ne_zero hz,Complex.exp_re]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.cos_nonneg_of_mem_Icc
  have he : ((2:ℂ)⁻¹) = ((1/2:ℝ):ℂ) := by norm_num
  rw [he,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im, mul_zero,zero_add,Complex.log_im]
  exact ⟨by linarith [Complex.neg_pi_lt_arg z],by linarith [Complex.arg_le_pi z]⟩

theorem root_sub_one_bound (z : ℂ) : ‖root z-1‖≤‖z-1‖ := by
  have he : (root z-1)*(root z+1)=z-1 := by
    linear_combination root_sq z
  have h1 : 1≤‖root z+1‖ := by
    have hr := Complex.abs_re_le_norm (root z+1)
    have hr' := le_abs_self (root z+1).re
    rw [Complex.add_re,Complex.one_re] at hr hr'
    linarith [root_re_nonneg z]
  have h := congrArg norm he
  rw [norm_mul] at h
  nlinarith [norm_nonneg (root z-1),mul_nonneg (norm_nonneg (root z-1)) (sub_nonneg.mpr h1)]

theorem ratio_error_linear (c : ℝ) (hc : c∈Icc (0:ℝ) 1) (u : ℂ) (hu : ‖u‖≤1/4) :
    ‖(1+(c:ℂ)*u)*(1+u^2)-1‖≤2*‖u‖ := by
  have he : (1+(c:ℂ)*u)*(1+u^2)-1=(c:ℂ)*u+u^2+(c:ℂ)*u^3 := by ring
  have h0 : ‖(c:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]; exact hc.2
  have h1 : ‖(c:ℂ)*u‖≤‖u‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg u) h0
  have h2 : ‖u^2‖≤(1/4)*‖u‖ := by
    rw [norm_pow,pow_two]; exact mul_le_mul_of_nonneg_right hu (norm_nonneg u)
  have h3 : ‖(c:ℂ)*u^3‖≤(1/16)*‖u‖ := by
    rw [show (c:ℂ)*u^3=((c:ℂ)*u)*u^2 by ring,norm_mul]
    calc
      _ ≤ ‖u‖*((1/4)*‖u‖) := mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
      _ ≤ _ := by nlinarith [mul_nonneg (sub_nonneg.mpr hu) (norm_nonneg u)]
  rw [he]
  calc
    _ ≤ ‖(c:ℂ)*u+u^2‖+‖(c:ℂ)*u^3‖ := norm_add_le _ _
    _ ≤ (‖(c:ℂ)*u‖+‖u^2‖)+‖(c:ℂ)*u^3‖ := add_le_add_right (norm_add_le _ _) _
    _ ≤ _ := by linarith [norm_nonneg u]

theorem annulusY_error (c s : ℝ) (hc : c∈Icc (0:ℝ) 1) (w : ℂ)
    (hw : w≠0) (hs : ‖(s:ℂ)^2/w^2‖≤1/4) :
    ‖annulusY c s w-w^3‖ ≤ 2*‖w‖*s^2 := by
  have hR := ratio_error_linear c hc ((s:ℂ)^2/w^2) hs
  have ha : (1+(c:ℂ)*((s:ℂ)^2/w^2))*(1+((s:ℂ)^2/w^2)^2)=annulusRatio c s w := by
    unfold annulusRatio
    rw [div_pow]
    ring
  rw [ha] at hR
  have hroot := (root_sub_one_bound (annulusRatio c s w)).trans hR
  rw [show annulusY c s w-w^3=w^3*(root (annulusRatio c s w)-1) by unfold annulusY; ring,norm_mul,norm_pow]
  calc
    _ ≤ ‖w‖^3*(2*‖(s:ℂ)^2/w^2‖) := mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = _ := by
      rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
      have hp : ‖w‖≠0 := norm_ne_zero_iff.mpr hw
      field_simp [hp]
      <;> ring

theorem annulusCoeff_error (c s : ℝ) (hc : c∈Icc (0:ℝ) 1) (w : ℂ)
    (hw : w≠0) (hs : ‖(s:ℂ)^2/w^2‖≤1/4) :
    ‖annulusCoeff c s w‖ ≤ 4*‖w‖^2*s^2 := by
  unfold annulusCoeff
  rw [norm_mul,norm_mul,Complex.norm_ofNat]
  calc
    _ ≤ (2*‖w‖*s^2)*(2*‖w‖) := mul_le_mul_of_nonneg_right (annulusY_error c s hc w hw hs) (by positivity)
    _ = _ := by ring

#print axioms root_re_nonneg
#print axioms root_sub_one_bound
#print axioms annulusY_error
#print axioms annulusCoeff_error
end ThomasYauPrimitive
