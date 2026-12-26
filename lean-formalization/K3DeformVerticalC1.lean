import K3DeformVerticalFTC
noncomputable section
open scoped ContDiff Topology Interval
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

set_option maxHeartbeats 1000000 in
theorem interval_continuous_of_joint {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : H→ℝ→E) (b x : H) (R : ℝ)
    (hF : ContinuousOn (fun y : H×ℝ=>F y.1 y.2) (ball b R ×ˢ Icc (0:ℝ) 1))
    (hx : x∈ball b R) [SecondCountableTopology E] :
    ContinuousAt (fun y=>∫ s in (0:ℝ)..1, F y s) x := by
  have hIO : Ι (0:ℝ) 1⊆Icc (0:ℝ) 1 := by
    rw [←uIcc_of_le (by norm_num : (0:ℝ)≤1)]; exact uIoc_subset_uIcc
  obtain ⟨ε,hε,hsub⟩ := exists_ball_subset_ball hx
  let δ := ε/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hδb : closedBall x δ⊆ball b R := (closedBall_subset_ball (by dsimp [δ]; linarith)).trans hsub
  have hsmall : ball x δ⊆ball b R := ball_subset_closedBall.trans hδb
  have hcx (y : H) (hy : y∈ball b R) : ContinuousOn (F y) (Icc (0:ℝ) 1) :=
    hF.comp (continuous_const.prodMk continuous_id).continuousOn (fun s hs=>⟨hy,hs⟩)
  obtain ⟨C,hC⟩ := ((isCompact_closedBall x δ).prod isCompact_Icc).exists_bound_of_continuousOn
    (hF.mono (fun y hy=>⟨hδb hy.1,hy.2⟩))
  apply intervalIntegral.continuousAt_of_dominated_interval (μ:=volume) (bound:=fun _=>C)
  · filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact ((hcx y hy).mono hIO).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [ball_mem_nhds x hδ] with y hy
    exact Filter.Eventually.of_forall (fun s hs=>hC (y,s) ⟨ball_subset_closedBall hy,hIO hs⟩)
  · exact continuous_const.intervalIntegrable _ _
  · apply Filter.Eventually.of_forall
    intro s hs
    have hw : ContinuousOn (fun y : H=>F y s) (ball b R) :=
      hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy=>⟨hy,hIO hs⟩)
    exact hw.continuousAt (isOpen_ball.mem_nhds hx)

theorem verticalPrimitive_deriv_cont (c : H→ℂ) (b : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) :
    ContinuousOn (fderiv ℂ (verticalPrimitive c b)) (ball b R) := by
  have h : ContinuousOn (fun y=>∫ s in (0:ℝ)..1, verticalIntegrandD c b y s) (ball b R) :=
    fun x hx=>(interval_continuous_of_joint _ b x R (verticalIntegrandD_cont c b R hc) hx).continuousWithinAt
  exact h.congr fun x hx=>(verticalPrimitive_hasFDerivAt c b x R hc hx).fderiv

theorem verticalPrimitive_C1 (c : H→ℂ) (b : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) :
    ContDiffOn ℂ 1 (verticalPrimitive c b) (ball b R) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  exact ⟨verticalPrimitive_holomorphic c b R hc,by simp,contDiffOn_zero.mpr (verticalPrimitive_deriv_cont c b R hc)⟩

theorem verticalStraightening_C1 (c : H→ℂ) (b : H) (R : ℝ)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) :
    ContDiffOn ℂ 1 (verticalStraightening c b) (ball b R) :=
  contDiff_fst.contDiffOn.prodMk (verticalPrimitive_C1 c b R hc)

#print axioms verticalPrimitive_C1
end ThomasYauDeform
