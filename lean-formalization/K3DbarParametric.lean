import K3DeformInnerAtlas
noncomputable section
open scoped ContDiff Topology Interval
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas
namespace ThomasYauDeform

-- The compact parameter rectangle requires no singular Cauchy kernel.
set_option maxHeartbeats 800000 in
theorem interval_continuous_joint_full {X E : Type*} [PseudoMetricSpace X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SecondCountableTopology E]
    (F : X→ℝ→E) (a b : ℝ) (hF : Continuous (fun y : X×ℝ=>F y.1 y.2)) :
    Continuous (fun x=>∫ s in a..b, F x s) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hIO : Ι a b⊆[[a,b]] := uIoc_subset_uIcc
  have hK : IsCompact (closedBall x 1 ×ˢ [[a,b]]) := (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  apply intervalIntegral.continuousAt_of_dominated_interval (μ:=volume) (bound:=fun _=>C)
  · exact Filter.Eventually.of_forall (fun y=>(hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · filter_upwards [ball_mem_nhds x (by norm_num : (0:ℝ)<1)] with y hy
    exact Filter.Eventually.of_forall (fun s hs=>hC (y,s) ⟨ball_subset_closedBall hy,hIO hs⟩)
  · exact continuous_const.intervalIntegrable _ _
  · exact Filter.Eventually.of_forall (fun t _=>(hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

set_option maxHeartbeats 800000 in
theorem interval_derivative_joint_full {X E : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SecondCountableTopology E] [SecondCountableTopology (X→L[ℝ]E)]
    (F : X→ℝ→E) (D : X→ℝ→X→L[ℝ]E) (a b : ℝ)
    (hF : Continuous (fun y : X×ℝ=>F y.1 y.2))
    (hD : Continuous (fun y : X×ℝ=>D y.1 y.2))
    (hd : ∀ x s, HasFDerivAt (fun y=>F y s) (D x s) x)
    (x : X) :
    HasFDerivAt (fun y=>∫ s in a..b, F y s) (∫ s in a..b, D x s) x := by
  have hIO : Ι a b⊆[[a,b]] := uIoc_subset_uIcc
  have hK : IsCompact (closedBall x 1 ×ˢ [[a,b]]) := (isCompact_closedBall x 1).prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hD.continuousOn
  apply intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ:=volume) (bound:=fun _=>C) (ε:=1) (by norm_num)
  · exact Filter.Eventually.of_forall (fun y=>(hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
  · exact (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun s hs y hy=>hC (y,s) ⟨ball_subset_closedBall hy,hIO hs⟩)
  · exact continuous_const.intervalIntegrable _ _
  · exact Filter.Eventually.of_forall (fun s _ y _=>hd y s)

#print axioms interval_derivative_joint_full
end ThomasYauDeform
