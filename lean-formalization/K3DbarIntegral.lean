import K3DbarPolar
noncomputable section
open scoped ContDiff Topology Interval ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory
set_option maxHeartbeats 800000
namespace ThomasYauDeform

def polarInner (f : ℂ→ℝ) (t : ℂ) (r : ℝ) : ℂ :=
    ∫ θ in (-Real.pi)..Real.pi, polarIntegrand f t r θ
def polarInnerD (f : ℂ→ℝ) (t : ℂ) (r : ℝ) : ℂ→L[ℝ]ℂ :=
    ∫ θ in (-Real.pi)..Real.pi, polarIntegrandD f t r θ

theorem polarInner_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun y : ℂ×ℝ=>polarInner f y.1 y.2) :=
  interval_continuous_joint_full (X:=ℂ×ℝ) (E:=ℂ) (fun (y : ℂ×ℝ) θ=>polarIntegrand f y.1 y.2 θ) (-Real.pi) Real.pi (polarIntegrand_cont f hf.continuous)

theorem polarInnerD_cont (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) :
    Continuous (fun y : ℂ×ℝ=>polarInnerD f y.1 y.2) :=
  interval_continuous_joint_full (X:=ℂ×ℝ) (E:=ℂ→L[ℝ]ℂ) (fun (y : ℂ×ℝ) θ=>polarIntegrandD f y.1 y.2 θ) (-Real.pi) Real.pi (polarIntegrandD_cont f hf)

theorem polarInner_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (t : ℂ) (r : ℝ) :
    HasFDerivAt (fun x=>polarInner f x r) (polarInnerD f t r) t := by
  let q : ℂ×ℝ→(ℂ×ℝ)×ℝ := fun y=>((y.1,r),y.2)
  have hq : Continuous q := (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  have hF : Continuous (fun y : ℂ×ℝ=>polarIntegrand f y.1 r y.2) := by
    change Continuous ((fun p : (ℂ×ℝ)×ℝ=>polarIntegrand f p.1.1 p.1.2 p.2) ∘ q)
    exact (polarIntegrand_cont f hf.continuous).comp hq
  have hD : Continuous (fun y : ℂ×ℝ=>polarIntegrandD f y.1 r y.2) := by
    change Continuous ((fun p : (ℂ×ℝ)×ℝ=>polarIntegrandD f p.1.1 p.1.2 p.2) ∘ q)
    exact (polarIntegrandD_cont f hf).comp hq
  exact interval_derivative_joint_full (X:=ℂ) (E:=ℂ)
    (fun x θ=>polarIntegrand f x r θ) (fun x θ=>polarIntegrandD f x r θ)
    (-Real.pi) Real.pi hF hD (fun x θ=>polarIntegrand_deriv f hf x r θ) t

def polarPrimitive (f : ℂ→ℝ) (R : ℝ) (t : ℂ) : ℂ :=
    ∫ r in (0:ℝ)..R, polarInner f t r
def polarPrimitiveD (f : ℂ→ℝ) (R : ℝ) (t : ℂ) : ℂ→L[ℝ]ℂ :=
    ∫ r in (0:ℝ)..R, polarInnerD f t r

theorem polarPrimitive_deriv (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (R : ℝ) (t : ℂ) :
    HasFDerivAt (polarPrimitive f R) (polarPrimitiveD f R t) t :=
  interval_derivative_joint_full (X:=ℂ) (E:=ℂ) (polarInner f) (polarInnerD f) 0 R
    (polarInner_cont f hf) (polarInnerD_cont f hf) (fun x r=>polarInner_deriv f hf x r) t

theorem polarPrimitive_C1 (f : ℂ→ℝ) (hf : ContDiff ℝ ∞ f) (R : ℝ) :
    ContDiff ℝ 1 (polarPrimitive f R) := by
  rw [show (1:WithTop ℕ∞)=0+1 from rfl,contDiff_succ_iff_fderiv]
  refine ⟨fun t=>(polarPrimitive_deriv f hf R t).differentiableAt,by simp,?_⟩
  rw [contDiff_zero]
  have h := interval_continuous_joint_full (X:=ℂ) (E:=ℂ→L[ℝ]ℂ) (polarInnerD f) 0 R (polarInnerD_cont f hf)
  exact h.congr (fun t=>(polarPrimitive_deriv f hf R t).fderiv.symm)

#print axioms polarPrimitive_deriv
#print axioms polarPrimitive_C1
end ThomasYauDeform
