import K3DeformAtlasCover
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
noncomputable section
open scoped ContDiff Topology Interval
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas
namespace ThomasYauDeform
abbrev fstC : H→L[ℂ]ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
abbrev sndC : H→L[ℂ]ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ

def verticalSegment (b x : H) (s : ℝ) : H := (x.1,b.2+(s:ℂ)*(x.2-b.2))
def verticalD (s : ℝ) : H→L[ℂ]H :=
  fstC.prod (0: H→L[ℂ]ℂ)+(s:ℂ) • ((0:H→L[ℂ]ℂ).prod sndC)

theorem verticalD_apply (s : ℝ) (u : H) : verticalD s u=(u.1,(s:ℂ)*u.2) := by
  simp [verticalD,Prod.ext_iff]

theorem verticalSegment_cont (b : H) : Continuous (fun y : H×ℝ=>verticalSegment b y.1 y.2) := by
  unfold verticalSegment
  fun_prop

theorem verticalD_cont : Continuous verticalD := by
  unfold verticalD
  fun_prop

theorem verticalSegment_mem_ball (b x : H) (R : ℝ) (hx : x∈ball b R)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : verticalSegment b x s∈ball b R := by
  rw [mem_ball,Prod.dist_eq,max_lt_iff] at hx ⊢
  refine ⟨hx.1,?_⟩
  change dist (b.2+(s:ℂ)*(x.2-b.2)) b.2<R
  rw [dist_eq_norm,add_comm,add_sub_cancel_right,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs.1]
  rw [dist_eq_norm] at hx
  have hn : 0≤‖x.2-b.2‖ := norm_nonneg _
  exact (mul_le_of_le_one_left hn hs.2).trans_lt hx.2

theorem verticalSegment_deriv (b x : H) (s : ℝ) :
    HasFDerivAt (fun y : H=>verticalSegment b y s) (verticalD s) x := by
  have h := (verticalD s).hasFDerivAt (x:=x)
  have he : (fun y : H=>verticalSegment b y s)=fun y=>verticalD s y+(0,b.2-(s:ℂ)*b.2) := by
    funext y
    rw [verticalD_apply]
    simp [verticalSegment,Prod.ext_iff]
    ring
  rw [he]
  exact h.add_const _

def verticalIntegrand (c : H→ℂ) (b x : H) (s : ℝ) : ℂ :=
    c (verticalSegment b x s)*(x.2-b.2)

def verticalIntegrandD (c : H→ℂ) (b x : H) (s : ℝ) : H→L[ℂ]ℂ :=
    c (verticalSegment b x s) • sndC + (x.2-b.2) • ((fderiv ℂ c (verticalSegment b x s)).comp (verticalD s))

theorem verticalIntegrand_deriv (c : H→ℂ) (b x : H) (s : ℝ)
    (hc : DifferentiableAt ℂ c (verticalSegment b x s)) :
    HasFDerivAt (fun y : H=>verticalIntegrand c b y s) (verticalIntegrandD c b x s) x := by
  exact (hc.hasFDerivAt.comp x (verticalSegment_deriv b x s)).mul (sndC.hasFDerivAt.sub_const b.2)

theorem verticalIntegrand_cont (c : H→ℂ) (b : H) (R : ℝ) (hc : ContinuousOn c (ball b R)) :
    ContinuousOn (fun y : H×ℝ=>verticalIntegrand c b y.1 y.2) (ball b R ×ˢ Icc (0:ℝ) 1) := by
  exact (hc.comp (verticalSegment_cont b).continuousOn (fun y hy=>verticalSegment_mem_ball b y.1 R hy.1 y.2 hy.2)).mul
    (continuous_fst.snd.sub continuous_const).continuousOn

theorem verticalIntegrandD_cont (c : H→ℂ) (b : H) (R : ℝ) (hc : ContDiffOn ℂ ∞ c (ball b R)) :
    ContinuousOn (fun y : H×ℝ=>verticalIntegrandD c b y.1 y.2) (ball b R ×ˢ Icc (0:ℝ) 1) := by
  have hs : MapsTo (fun y : H×ℝ=>verticalSegment b y.1 y.2) (ball b R ×ˢ Icc (0:ℝ) 1) (ball b R) :=
     fun y hy=>verticalSegment_mem_ball b y.1 R hy.1 y.2 hy.2
  have h1 := hc.continuousOn.comp (verticalSegment_cont b).continuousOn hs
  have h2 := (hc.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).comp (verticalSegment_cont b).continuousOn hs
  exact (h1.smul continuousOn_const).add
    ((continuous_fst.snd.sub continuous_const).continuousOn.smul (h2.clm_comp (verticalD_cont.comp continuous_snd).continuousOn))

def verticalPrimitive (c : H→ℂ) (b x : H) : ℂ :=
    ∫ s in (0:ℝ)..1, verticalIntegrand c b x s

set_option maxHeartbeats 1000000 in
theorem verticalPrimitive_hasFDerivAt (c : H→ℂ) (b x : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) (hx : x∈ball b R) :
    HasFDerivAt (verticalPrimitive c b) (∫ s in (0:ℝ)..1, verticalIntegrandD c b x s) x := by
  have hIC : [[(0:ℝ),1]]=Icc (0:ℝ) 1 := uIcc_of_le (by norm_num)
  have hIO : Ι (0:ℝ) 1⊆Icc (0:ℝ) 1 := by rw [←hIC]; exact uIoc_subset_uIcc
  obtain ⟨ε,hε,hsub⟩ := exists_ball_subset_ball hx
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδb : closedBall x δ⊆ball b R := (closedBall_subset_ball (by dsimp [δ]; linarith)).trans hsub
  have hsmall : ball x δ⊆ball b R := ball_subset_closedBall.trans hδb
  have hF := verticalIntegrand_cont c b R hc.continuousOn
  have hD := verticalIntegrandD_cont c b R hc
  have hcx (y : H) (hy : y∈ball b R) : ContinuousOn (verticalIntegrand c b y) (Icc (0:ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>⟨hy,hs⟩)
  have hDx : ContinuousOn (verticalIntegrandD c b x) (Icc (0:ℝ) 1) :=
    hD.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>⟨hx,hs⟩)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x δ).prod isCompact_Icc).exists_bound_of_continuousOn
    (hD.mono (fun y hy=>⟨hδb hy.1,hy.2⟩))
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (bound:=fun _=>C) hδ
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact ((hcx y hy).mono hIO).aestronglyMeasurable measurableSet_uIoc
  · rw [←hIC] at hcx
    exact (hcx x hx).intervalIntegrable
  · exact (hDx.mono hIO).aestronglyMeasurable measurableSet_uIoc
  · exact Filter.Eventually.of_forall (fun s hs y hy=>hC (y,s) ⟨ball_subset_closedBall hy,hIO hs⟩)
  · exact continuous_const.intervalIntegrable _ _
  · exact Filter.Eventually.of_forall (fun s hs y hy=>verticalIntegrand_deriv c b y s
      ((hc.contDiffAt (isOpen_ball.mem_nhds (verticalSegment_mem_ball b y R (hsmall hy) s (hIO hs)))).differentiableAt (by simp)))

#print axioms verticalPrimitive_hasFDerivAt
end ThomasYauDeform
