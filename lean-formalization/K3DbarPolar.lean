import K3DbarParametric
noncomputable section
open scoped ContDiff Topology Interval ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory
namespace ThomasYauDeform

def polarUnit (θ : ℝ) : ℂ := (Real.cos θ:ℂ)+Complex.I*(Real.sin θ:ℂ)
def polarPoint (t : ℂ) (r θ : ℝ) : ℂ := t-(r:ℂ)*polarUnit θ

theorem polarUnit_cont : ContDiff ℝ ∞ polarUnit := by
  unfold polarUnit
  exact (Complex.ofRealCLM.contDiff.comp Real.contDiff_cos).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp Real.contDiff_sin))

theorem polarUnit_norm (θ : ℝ) : ‖polarUnit θ‖=1 := by
  have hh : Complex.normSq (polarUnit θ)=1 := by
    simp only [polarUnit,Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [Complex.normSq_eq_norm_sq] at hh
  nlinarith [norm_nonneg (polarUnit θ)]

theorem polarUnit_deriv (θ : ℝ) : HasDerivAt polarUnit (Complex.I*polarUnit θ) θ := by
  have hc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_cos θ)
  have hs := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ (Real.hasDerivAt_sin θ)
  have h := hc.add (hs.const_mul Complex.I)
  convert h using 1
  simp only [polarUnit,Complex.ofRealCLM_apply,Complex.ofReal_neg]
  rw [mul_add,←mul_assoc,Complex.I_mul_I]
  ring

theorem polarPoint_cont : Continuous (fun p : (ℂ×ℝ)×ℝ=>polarPoint p.1.1 p.1.2 p.2) := by
  unfold polarPoint
  exact continuous_fst.fst.sub ((Complex.continuous_ofReal.comp continuous_fst.snd).mul
    (polarUnit_cont.continuous.comp continuous_snd))

theorem polarPoint_t_deriv (t : ℂ) (r θ : ℝ) :
    HasFDerivAt (fun q=>polarPoint q r θ) (ContinuousLinearMap.id ℝ ℂ) t :=
  (hasFDerivAt_id t).sub_const _

theorem polarPoint_r_deriv (t : ℂ) (r θ : ℝ) :
    HasDerivAt (fun s=>polarPoint t s θ) (-polarUnit θ) r := by
  have h := (Complex.ofRealCLM.hasFDerivAt (x:=r)).hasDerivAt
  have hh := (h.mul_const (polarUnit θ)).const_sub t
  simpa [polarPoint,Complex.ofRealCLM_apply] using hh

theorem polarPoint_θ_deriv (t : ℂ) (r θ : ℝ) :
    HasDerivAt (fun s=>polarPoint t r s) (-(r:ℂ)*Complex.I*polarUnit θ) θ := by
  have h := ((polarUnit_deriv θ).const_mul (r:ℂ)).const_sub t
  convert h using 1 ; ring

def polarIntegrand (f : ℂ→ℝ) (t : ℂ) (r θ : ℝ) : ℂ :=
    star (polarUnit θ)*(f (polarPoint t r θ):ℂ)

def polarIntegrandD (f : ℂ→ℝ) (t : ℂ) (r θ : ℝ) : ℂ→L[ℝ]ℂ :=
    star (polarUnit θ) • (Complex.ofRealCLM.comp (fderiv ℝ f (polarPoint t r θ)))

theorem polarIntegrand_cont (f : ℂ→ℝ) (hf : Continuous f) :
    Continuous (fun p : (ℂ×ℝ)×ℝ=>polarIntegrand f p.1.1 p.1.2 p.2) := by
  unfold polarIntegrand
  exact (polarUnit_cont.continuous.comp continuous_snd).star.mul (Complex.continuous_ofReal.comp (hf.comp polarPoint_cont))

theorem polarIntegrandD_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun p : (ℂ×ℝ)×ℝ=>polarIntegrandD f p.1.1 p.1.2 p.2) := by
  unfold polarIntegrandD
  exact (polarUnit_cont.continuous.comp continuous_snd).star.smul
    (continuous_const.clm_comp ((hf.continuous_fderiv (by simp)).comp polarPoint_cont))

theorem polarIntegrand_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r θ : ℝ) :
    HasFDerivAt (fun q=>polarIntegrand f q r θ) (polarIntegrandD f t r θ) t := by
  have hi := ((hf.differentiable (by simp) (polarPoint t r θ)).hasFDerivAt.comp t (polarPoint_t_deriv t r θ))
  have h := (Complex.ofRealCLM.hasFDerivAt.comp t hi).const_mul (star (polarUnit θ))
  simpa [polarIntegrand,polarIntegrandD,ContinuousLinearMap.comp_id] using h

#print axioms polarIntegrand_deriv
end ThomasYauDeform
