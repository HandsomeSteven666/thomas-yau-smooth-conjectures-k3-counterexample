import K3DbarAngularFTC
import K3DbarIntegral
noncomputable section
open scoped ContDiff Topology Interval ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory
namespace ThomasYauDeform

-- The dbar expression is itself a bounded real-linear functional of the
-- derivative. Commute it with Bochner integration as a single map.
def dbarEval : (ℂ→L[ℝ]ℂ)→L[ℝ]ℂ where
  toFun L := L 1+Complex.I*L Complex.I
  map_add' L M := by simp; ring
  map_smul' r L := by simp [Complex.real_smul]; ring
  cont := by
    exact (continuous_id.clm_apply continuous_const).add
      (continuous_const.mul (continuous_id.clm_apply continuous_const))

theorem dbarEval_apply (L : ℂ→L[ℝ]ℂ) :
    dbarEval L=L 1+Complex.I*L Complex.I := rfl

theorem dbarEval_integral (F : ℝ→ℂ→L[ℝ]ℂ) (a b : ℝ)
    (hf : IntervalIntegrable F volume a b) :
    dbarEval (∫ s in a..b,F s)=∫ s in a..b,dbarEval (F s) :=
  (dbarEval.intervalIntegral_comp_comm hf).symm

theorem polarIntegrandD_cont_θ (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    Continuous (fun θ : ℝ=>polarIntegrandD f t r θ) := by
  let q : ℝ→(ℂ×ℝ)×ℝ := fun θ=>((t,r),θ)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  change Continuous ((fun p : (ℂ×ℝ)×ℝ=>polarIntegrandD f p.1.1 p.1.2 p.2) ∘ q)
  exact (polarIntegrandD_cont f hf).comp hq

theorem radial_cont_θ (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    Continuous (fun θ : ℝ=>polarRadialD f t r θ) := by
  let q : ℝ→(ℂ×ℝ)×ℝ := fun θ=>((t,r),θ)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  change Continuous ((fun p : (ℂ×ℝ)×ℝ=>polarRadialD f p.1.1 p.1.2 p.2) ∘ q)
  exact (polarRadialD_cont f hf).comp hq

theorem angular_cont_θ (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    Continuous (fun θ : ℝ=>polarAngularD f t r θ) := by
  let q : ℝ→(ℂ×ℝ)×ℝ := fun θ=>((t,r),θ)
  have hq : Continuous q := continuous_const.prodMk continuous_id
  change Continuous ((fun p : (ℂ×ℝ)×ℝ=>polarAngularD f p.1.1 p.1.2 p.2) ∘ q)
  exact (polarAngularD_cont f hf).comp hq

set_option maxHeartbeats 400000 in
theorem inner_dbar_eval (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) (hr : r≠0) :
    dbarEval (polarInnerD f t r)=
      -(↑(∫ θ in (-Real.pi)..Real.pi, polarRadialD f t r θ):ℂ) := by
  let F : ℝ→ℂ→L[ℝ]ℂ := fun θ=>polarIntegrandD f t r θ
  let A : ℝ→ℂ := fun θ=>(polarRadialD f t r θ:ℂ)
  let B : ℝ→ℂ := fun θ=>(polarAngularD f t r θ:ℂ)
  have hD : Continuous F := polarIntegrandD_cont_θ f hf t r
  have hA : Continuous A := Complex.continuous_ofReal.comp (radial_cont_θ f hf t r)
  have hB : Continuous B := Complex.continuous_ofReal.comp (angular_cont_θ f hf t r)
  change dbarEval (∫ θ in (-Real.pi)..Real.pi, F θ)=_
  rw [dbarEval_integral F _ _ (hD.intervalIntegrable _ _)]
  have he : (fun θ=>dbarEval (F θ)) = (fun θ=>-A θ-(Complex.I/(r:ℂ))*B θ) := by
    funext θ
    exact polar_dbar_identity f t r θ hr
  rw [he,intervalIntegral.integral_sub (hA.neg.intervalIntegrable _ _)
    ((continuous_const.mul hB).intervalIntegrable _ _),
    intervalIntegral.integral_neg,intervalIntegral.integral_const_mul]
  have hA' : (∫ θ in (-Real.pi)..Real.pi,A θ) =
      ↑(∫ θ in (-Real.pi)..Real.pi,polarRadialD f t r θ) :=
    intervalIntegral.integral_ofReal
  have hB' : (∫ θ in (-Real.pi)..Real.pi,B θ) =0 := by
    change (∫ θ in (-Real.pi)..Real.pi,(polarAngularD f t r θ:ℂ))=0
    rw [intervalIntegral.integral_ofReal,angular_integral_zero f hf t r]
    simp
  rw [hA',hB',mul_zero,sub_zero]

theorem inner_dbar_integral (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) (hr : r≠0) :
    polarInnerD f t r 1+Complex.I*polarInnerD f t r Complex.I=
      -(↑(∫ θ in (-Real.pi)..Real.pi, polarRadialD f t r θ):ℂ) :=
  inner_dbar_eval f hf t r hr

#print axioms inner_dbar_integral
end ThomasYauDeform
