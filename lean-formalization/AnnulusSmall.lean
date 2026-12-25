import AnnulusExactness
noncomputable section
open Set
namespace ThomasYauPrimitive
theorem smallRatio_re (c : ℝ) (hc : c∈Icc (0:ℝ) 1) (u : ℂ) (hu : ‖u‖≤1/4) :
    0 < ((1+(c:ℂ)*u)*(1+u^2)).re := by
  have he : (1+(c:ℂ)*u)*(1+u^2)-1=(c:ℂ)*u+u^2+(c:ℂ)*u^3 := by ring
  have h0 : ‖(c:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]; exact hc.2
  have h1 : ‖(c:ℂ)*u‖≤1/4 := by
    rw [norm_mul]; nlinarith [norm_nonneg u, mul_nonneg (sub_nonneg.mpr h0) (norm_nonneg u)]
  have h2 : ‖u^2‖≤1/16 := by
    rw [norm_pow]; nlinarith [norm_nonneg u, mul_nonneg (sub_nonneg.mpr hu) (norm_nonneg u)]
  have h3 : ‖(c:ℂ)*u^3‖≤1/64 := by
    rw [show (c:ℂ)*u^3=((c:ℂ)*u)*u^2 by ring,norm_mul]
    nlinarith [norm_nonneg ((c:ℂ)*u),norm_nonneg (u^2),mul_nonneg (sub_nonneg.mpr h1) (norm_nonneg (u^2)),mul_nonneg (sub_nonneg.mpr h2) (show 0 ≤ (1:ℝ)/4 by norm_num)]
  have hb : ‖(1+(c:ℂ)*u)*(1+u^2)-1‖≤21/64 := by
    rw [he]
    calc
      _ ≤ ‖(c:ℂ)*u+u^2‖+‖(c:ℂ)*u^3‖ := norm_add_le _ _
      _ ≤ (‖(c:ℂ)*u‖+‖u^2‖)+‖(c:ℂ)*u^3‖ := add_le_add_right (norm_add_le _ _) _
      _ ≤ _ := by linarith
  have hr := Complex.abs_re_le_norm ((1+(c:ℂ)*u)*(1+u^2)-1)
  rw [Complex.sub_re,Complex.one_re] at hr
  have hn := neg_le_abs (((1+(c:ℂ)*u)*(1+u^2)).re-1)
  linarith
theorem annulusGood_small (c s : ℝ) (hc : c∈Icc (0:ℝ) 1) (w : ℂ)
    (hw : w≠0) (hs : ‖(s:ℂ)^2/w^2‖≤1/4) : w∈annulusGood c s := by
  refine ⟨hw,?_⟩
  unfold annulusRatio
  have h := smallRatio_re c hc ((s:ℂ)^2/w^2) hs
  rw [div_pow] at h
  convert h using 2 <;> ring
#print axioms smallRatio_re
#print axioms annulusGood_small
end ThomasYauPrimitive
