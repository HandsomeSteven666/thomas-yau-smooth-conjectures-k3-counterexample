import K3DbarInnerIntegral
noncomputable section
open scoped ContDiff Topology Interval ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory
namespace ThomasYauDeform

def polarAverage (f : ℂ→ℝ) (t : ℂ) (r : ℝ) : ℝ :=
    ∫ θ in (-Real.pi)..Real.pi, f (polarPoint t r θ)

def polarAverageD (f : ℂ→ℝ) (t : ℂ) (r θ : ℝ) : ℝ→L[ℝ]ℝ :=
    polarRadialD f t r θ • (1:ℝ→L[ℝ]ℝ)

theorem radial_cont_pair (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) :
    Continuous (fun y : ℝ×ℝ=>polarRadialD f t y.1 y.2) := by
  let q : ℝ×ℝ→(ℂ×ℝ)×ℝ := fun y=>((t,y.1),y.2)
  have hq : Continuous q := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  change Continuous ((fun p : (ℂ×ℝ)×ℝ=>polarRadialD f p.1.1 p.1.2 p.2) ∘ q)
  exact (polarRadialD_cont f hf).comp hq

theorem polarAverage_integrand_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) :
    Continuous (fun y : ℝ×ℝ=>f (polarPoint t y.1 y.2)) := by
  let q : ℝ×ℝ→(ℂ×ℝ)×ℝ := fun y=>((t,y.1),y.2)
  have hq : Continuous q := (continuous_const.prodMk continuous_fst).prodMk continuous_snd
  change Continuous (f ∘ (fun p : (ℂ×ℝ)×ℝ=>polarPoint p.1.1 p.1.2 p.2) ∘ q)
  exact hf.continuous.comp (polarPoint_cont.comp hq)

theorem polarAverageD_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) :
    Continuous (fun y : ℝ×ℝ=>polarAverageD f t y.1 y.2) :=
  (radial_cont_pair f hf t).smul continuous_const

theorem polarAverage_integrand_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r θ : ℝ) :
    HasFDerivAt (fun s=>f (polarPoint t s θ)) (polarAverageD f t r θ) r := by
  have h := (polar_radial_deriv f hf t r θ).hasFDerivAt
  have he : (1:ℝ→L[ℝ]ℝ).smulRight (polarRadialD f t r θ)=polarAverageD f t r θ := by
    apply ContinuousLinearMap.ext
    intro s
    simp [polarAverageD,mul_comm]
  rw [he] at h
  exact h

theorem polarAverage_hasFDerivAt (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    HasFDerivAt (polarAverage f t) (∫ θ in (-Real.pi)..Real.pi, polarAverageD f t r θ) r :=
  interval_derivative_joint_full (X:=ℝ) (E:=ℝ) (fun s θ=>f (polarPoint t s θ)) (polarAverageD f t)
    (-Real.pi) Real.pi (polarAverage_integrand_cont f hf t) (polarAverageD_cont f hf t)
    (polarAverage_integrand_deriv f hf t) r

theorem polarAverage_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    HasDerivAt (polarAverage f t) (∫ θ in (-Real.pi)..Real.pi, polarRadialD f t r θ) r := by
  have h := (polarAverage_hasFDerivAt f hf t r).hasDerivAt
  have hD : Continuous (polarAverageD f t r) := by
    change Continuous (fun θ : ℝ=>polarRadialD f t r θ • (1:ℝ→L[ℝ]ℝ))
    exact (radial_cont_θ f hf t r).smul continuous_const
  rw [ContinuousLinearMap.intervalIntegral_apply (hD.intervalIntegrable _ _)] at h
  simpa [polarAverageD] using h

theorem angular_mean_radial_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) :
    Continuous (fun r=>∫ θ in (-Real.pi)..Real.pi,polarRadialD f t r θ) :=
  interval_continuous_joint_full (X:=ℝ) (E:=ℝ) (polarRadialD f t) (-Real.pi) Real.pi (radial_cont_pair f hf t)

theorem polarAverage_outer_FTC (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (R : ℝ) :
    (∫ r in (0:ℝ)..R, ∫ θ in (-Real.pi)..Real.pi,polarRadialD f t r θ)=
      polarAverage f t R-polarAverage f t 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _=>polarAverage_deriv f hf t r)
    ((angular_mean_radial_cont f hf t).intervalIntegrable _ _)

#print axioms polarAverage_outer_FTC
end ThomasYauDeform
