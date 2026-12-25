import AnnulusSmall
noncomputable section
open Set Filter
open scoped Topology
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def realFormCoeff (D : ℂ →L[ℝ] ℝ) : ℂ := (D 1:ℂ)-(D Complex.I:ℂ)*Complex.I

theorem realFormCoeff_apply (D : ℂ →L[ℝ] ℝ) (v : ℂ) :
    (realFormCoeff D*v).re=D v := by
  have he : v=v.re • (1:ℂ)+v.im • Complex.I := by
    apply Complex.ext <;> simp [Complex.smul_re,Complex.smul_im]
  have hd : D v=v.re*D 1+v.im*D Complex.I := by
    rw [show D v=D (v.re • (1:ℂ)+v.im • Complex.I) from congrArg D he]
    rw [map_add, map_smul, map_smul]
    rfl
  rw [hd]
  simp [realFormCoeff,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
  ring

theorem realFormCoeff_unique (D : ℂ →L[ℝ] ℝ) (a : ℂ)
    (h : ∀ v : ℂ, (a*v).re=D v) : a=realFormCoeff D := by
  have h1 := h 1
  have hi := h Complex.I
  apply Complex.ext
  · simpa [realFormCoeff,Complex.mul_re] using h1
  · simp [realFormCoeff,Complex.sub_im,Complex.mul_im]
    rw [Complex.mul_re,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_sub] at hi
    linarith

def cutoffY (f chi : ℂ→ℝ) (w : ℂ) : ℂ :=
  w^3+realFormCoeff (fderiv ℝ (fun v => chi v*f v) w)/(2*w)

theorem cutoffY_form (f chi : ℂ→ℝ) (w : ℂ) (hw : w≠0) (v : ℂ) :
    ((cutoffY f chi w-w^3)*(2*w)*v).re=fderiv ℝ (fun u => chi u*f u) w v := by
  rw [cutoffY,add_sub_cancel_left,div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hw)]
  exact realFormCoeff_apply _ _

theorem cutoffY_unique (f chi : ℂ→ℝ) (w : ℂ) (hw : w≠0) (y : ℂ)
    (h : ∀ v : ℂ, ((y-w^3)*(2*w)*v).re=fderiv ℝ (fun u => chi u*f u) w v) :
    y=cutoffY f chi w := by
  have he := realFormCoeff_unique _ _ h
  unfold cutoffY
  have hn : 2*w≠0 := mul_ne_zero (by norm_num) hw
  rw [← he,mul_div_cancel_right₀ _ hn]
  ring

theorem cutoffY_inner (c s : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s)
    (chi : ℂ→ℝ) (hchi : chi =ᶠ[𝓝 w] fun _ => 1) :
    cutoffY (annulusPrimitive c s hc hs G) chi w=annulusY c s w := by
  have hd := annulusPrimitive_deriv c s hc hs hG w hw
  have he : (fun v => chi v*annulusPrimitive c s hc hs G v) =ᶠ[𝓝 w] annulusPrimitive c s hc hs G := by
    filter_upwards [hchi] with v hv
    rw [hv,one_mul]
  have hder := hd.congr_of_eventuallyEq he
  symm
  apply cutoffY_unique _ _ _ hw.1
  intro v
  rw [hder.fderiv]
  rfl

theorem cutoffY_outer (f chi : ℂ→ℝ) (w : ℂ) (hw : w≠0)
    (hchi : chi =ᶠ[𝓝 w] fun _ => 0) : cutoffY f chi w=w^3 := by
  have he : (fun v => chi v*f v) =ᶠ[𝓝 w] fun _ => (0:ℝ) := by
    filter_upwards [hchi] with v hv
    rw [hv,zero_mul]
  have hd0 : HasFDerivAt (fun _ : ℂ => (0:ℝ)) (0 : ℂ→L[ℝ]ℝ) w := hasFDerivAt_const _ _
  have hd := hd0.congr_of_eventuallyEq he
  symm
  apply cutoffY_unique _ _ _ hw
  intro v
  rw [hd.fderiv]
  simp

#print axioms realFormCoeff_apply
#print axioms cutoffY_form
#print axioms cutoffY_unique
#print axioms cutoffY_inner
#print axioms cutoffY_outer
end ThomasYauPrimitive
