import K3DbarPolar
noncomputable section
open scoped ContDiff Topology Interval ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory
namespace ThomasYauDeform

theorem complex_real_basis (L : ℂ→L[ℝ]ℝ) (u : ℂ) :
    L u=u.re*L 1+u.im*L Complex.I := by
  have he : u=u.re • (1:ℂ)+u.im • Complex.I := by
    simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im u).symm
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  rfl

def polarRadialD (f : ℂ→ℝ) (t : ℂ) (r θ : ℝ) : ℝ :=
    fderiv ℝ f (polarPoint t r θ) (-polarUnit θ)
def polarAngularD (f : ℂ→ℝ) (t : ℂ) (r θ : ℝ) : ℝ :=
    fderiv ℝ f (polarPoint t r θ) (-(r:ℂ)*Complex.I*polarUnit θ)

theorem polar_radial_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r θ : ℝ) :
    HasDerivAt (fun s=>f (polarPoint t s θ)) (polarRadialD f t r θ) r :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r (polarPoint_r_deriv t r θ)

theorem polar_angular_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r θ : ℝ) :
    HasDerivAt (fun s=>f (polarPoint t r s)) (polarAngularD f t r θ) θ :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt θ (polarPoint_θ_deriv t r θ)

theorem polarRadialD_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : (ℂ×ℝ)×ℝ=>polarRadialD f p.1.1 p.1.2 p.2) := by
  unfold polarRadialD
  exact ((hf.continuous_fderiv (by simp)).comp polarPoint_cont).clm_apply
    (polarUnit_cont.continuous.comp continuous_snd).neg

theorem polarAngularD_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : (ℂ×ℝ)×ℝ=>polarAngularD f p.1.1 p.1.2 p.2) := by
  unfold polarAngularD
  exact ((hf.continuous_fderiv (by simp)).comp polarPoint_cont).clm_apply
    (((Complex.continuous_ofReal.comp continuous_fst.snd).neg.mul continuous_const).mul
      (polarUnit_cont.continuous.comp continuous_snd))

theorem polarUnit_endpoint : polarUnit (-Real.pi)=polarUnit Real.pi := by
  simp [polarUnit,Real.cos_neg,Real.sin_neg,Real.cos_pi,Real.sin_pi]

theorem angular_integral_zero (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    (∫ θ in (-Real.pi)..Real.pi, polarAngularD f t r θ)=0 := by
  have hc := (polarAngularD_cont f hf).comp (continuous_const.prodMk continuous_id :
    Continuous (fun θ : ℝ=>((t,r),θ)))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _=>polar_angular_deriv f hf t r θ) (hc.intervalIntegrable _ _)]
  simp [polarPoint,polarUnit_endpoint]

theorem polarUnit_re (θ : ℝ) : (polarUnit θ).re=Real.cos θ := by
  simp only [polarUnit,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem polarUnit_im (θ : ℝ) : (polarUnit θ).im=Real.sin θ := by
  simp only [polarUnit,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem polar_dbar_identity (f : ℂ→ℝ) (t : ℂ) (r θ : ℝ) (hr : r≠0) :
    polarIntegrandD f t r θ 1+Complex.I*polarIntegrandD f t r θ Complex.I=
      -(polarRadialD f t r θ:ℂ)-(Complex.I/(r:ℂ))*(polarAngularD f t r θ:ℂ) := by
  let L := fderiv ℝ f (polarPoint t r θ)
  have hrad : polarRadialD f t r θ =
      -(Real.cos θ*L 1+Real.sin θ*L Complex.I) := by
    change L (-polarUnit θ)=_
    rw [map_neg,complex_real_basis,polarUnit_re,polarUnit_im]
  have hang : polarAngularD f t r θ =
      r*(Real.sin θ*L 1-Real.cos θ*L Complex.I) := by
    change L (-(r:ℂ)*Complex.I*polarUnit θ)=_
    rw [complex_real_basis]
    simp only [Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,polarUnit_re,polarUnit_im]
    ring
  have hD (v : ℂ) : polarIntegrandD f t r θ v=star (polarUnit θ)*(L v:ℂ) := rfl
  rw [hD,hD,hrad,hang]
  have hr' : (r:ℂ)≠0 := by exact_mod_cast hr
  have hu : star (polarUnit θ)=(Real.cos θ:ℂ)-Complex.I*(Real.sin θ:ℂ) := by
    apply Complex.ext <;> simp only [Complex.star_def,Complex.conj_re,Complex.conj_im,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,polarUnit_re,polarUnit_im] <;> ring
  rw [hu]
  push_cast
  field_simp [hr']
  simp only [←Complex.ofReal_cos,←Complex.ofReal_sin]
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms polar_dbar_identity
#print axioms angular_integral_zero
end ThomasYauDeform
