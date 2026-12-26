import K3DeformVerticalPrimitive
noncomputable section
open scoped ContDiff Topology Interval
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

theorem verticalSegment_real_deriv (b x : H) (s : ℝ) :
    HasDerivAt (verticalSegment b x) (0,x.2-b.2) s := by
  have h := ((hasDerivAt_id s).smul_const ((0,x.2-b.2):H)).const_add (x.1,b.2)
  have he : verticalSegment b x = (fun t : ℝ=>(x.1,b.2)+t • ((0,x.2-b.2):H)) := by
    funext t
    simp [verticalSegment,Complex.real_smul]
  rw [he]
  simpa only [id_eq,one_smul] using h

theorem vertical_derivative_eval (c : H→ℂ) (b x : H) (s : ℝ) :
    verticalIntegrandD c b x s (0,1)=c (verticalSegment b x s)+
      (s:ℂ)*fderiv ℂ c (verticalSegment b x s) (0,x.2-b.2) := by
  unfold verticalIntegrandD
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply,
    verticalD_apply,mul_one,smul_eq_mul]
  have he : ((0,(s:ℂ)):H) = (s:ℂ) • ((0,1):H) := by simp
  have he' : ((0,x.2-b.2):H) = (x.2-b.2) • ((0,1):H) := by simp
  rw [he,he',map_smul,map_smul]
  simp [smul_eq_mul]
  ring

theorem vertical_integrand_eq_real_derivative (c : H→ℂ) (b x : H) (s : ℝ)
    (hc : DifferentiableAt ℂ c (verticalSegment b x s)) :
    HasDerivAt (fun t : ℝ=>t • c (verticalSegment b x t))
      (verticalIntegrandD c b x s (0,1)) s := by
  have h := (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s (verticalSegment_real_deriv b x s)
  have h' := (hasDerivAt_id s).smul h
  rw [vertical_derivative_eval]
  simpa [Function.comp_def,Complex.real_smul,add_comm] using h'

set_option maxHeartbeats 1000000 in
theorem verticalPrimitive_fibre_deriv (c : H→ℂ) (b x : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) (hx : x∈ball b R) :
    fderiv ℂ (verticalPrimitive c b) x (0,1)=c x := by
  have hd := verticalPrimitive_hasFDerivAt c b x R hc hx
  rw [hd.fderiv]
  have hi : ContinuousOn (verticalIntegrandD c b x) (Icc (0:ℝ) 1) :=
    (verticalIntegrandD_cont c b R hc).comp (continuous_const.prodMk continuous_id).continuousOn
      (fun s hs=>⟨hx,hs⟩)
  have hi' : ContinuousOn (verticalIntegrandD c b x) [[(0:ℝ),1]] := by
    rw [uIcc_of_le (by norm_num)]; exact hi
  rw [ContinuousLinearMap.intervalIntegral_apply hi'.intervalIntegrable]
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t : ℝ=>t • c (verticalSegment b x t))
    (f':=fun t : ℝ=>verticalIntegrandD c b x t (0,1))
    (a:=0) (b:=1)
    (fun s hs=>vertical_integrand_eq_real_derivative c b x s
      ((hc.contDiffAt (isOpen_ball.mem_nhds (verticalSegment_mem_ball b x R hx s
        (by simpa only [uIcc_of_le (by norm_num : (0:ℝ)≤1)] using hs)))).differentiableAt (by simp)))
    (hi'.clm_apply continuousOn_const).intervalIntegrable
  rw [he]
  simp [verticalSegment]

-- Explicit local holomorphic primitive coordinate: its derivative is
-- complex-linear on the whole ball, and the fibre derivative equals c.
theorem verticalPrimitive_holomorphic (c : H→ℂ) (b : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) :
    DifferentiableOn ℂ (verticalPrimitive c b) (ball b R) :=
  fun x hx=>(verticalPrimitive_hasFDerivAt c b x R hc hx).differentiableAt.differentiableWithinAt

def verticalStraightening (c : H→ℂ) (b x : H) : H := (x.1,verticalPrimitive c b x)

theorem verticalStraightening_wedge (c : H→ℂ) (b x : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) (hx : x∈ball b R) (u v : H) :
    wedge (fderiv ℂ (verticalStraightening c b) x u) (fderiv ℂ (verticalStraightening c b) x v)
      = c x*wedge u v := by
  have h := fstC.hasFDerivAt.prodMk (verticalPrimitive_hasFDerivAt c b x R hc hx)
  have hD : fderiv ℂ (verticalStraightening c b) x =
      fstC.prod (fderiv ℂ (verticalPrimitive c b) x) := by
    rw [(show HasFDerivAt (verticalStraightening c b) _ x from h).fderiv,
      (verticalPrimitive_hasFDerivAt c b x R hc hx).fderiv]
  rw [hD,adapted_wedge_linear]
  simp [wedge,verticalPrimitive_fibre_deriv c b x R hc hx]

#print axioms verticalPrimitive_fibre_deriv
#print axioms verticalPrimitive_holomorphic
#print axioms verticalStraightening_wedge
end ThomasYauDeform
