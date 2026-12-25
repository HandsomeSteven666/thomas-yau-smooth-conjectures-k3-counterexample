import GraphCurveEquiv
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set
def loopSpeed (t : unitInterval) : unitInterval :=
  ⟨min (max (2*(t:ℝ)-1/2) 0) 1, le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩
theorem curveEquiv_horizontal_center (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (horizontal c hc.le t) = petalOrigin := by
  have h : graphEdge c hc.le 0 false (unitInterval.symm t)=horizontal c hc.le t := by
    simp [graphEdge,edgePlus,unitInterval.symm_symm]
  rw [← h,actualCurveBouquet_on_edge]
  exact (petalMk_eq_center _).mpr (Or.inl rfl)
theorem curveEquiv_flip_horizontal_center (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (flip c (horizontal c hc.le t)) = petalOrigin := by
  have h : graphEdge c hc.le 0 true (unitInterval.symm t)=flip c (horizontal c hc.le t) := by
    simp [graphEdge,edgePlus,unitInterval.symm_symm]
  rw [← h,actualCurveBouquet_on_edge]
  exact (petalMk_eq_center _).mpr (Or.inl rfl)
theorem curveEquiv_up (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (up c hc.le t) = petalMk (thetaParam ((1,false),t)) := by
  have h : graphEdge c hc.le 1 false t=up c hc.le t := by simp [graphEdge,edgePlus]
  rw [← h,actualCurveBouquet_on_edge]
theorem curveEquiv_flip_up (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (flip c (up c hc.le t)) = petalMk (thetaParam ((1,true),t)) := by
  have h : graphEdge c hc.le 1 true t=flip c (up c hc.le t) := by simp [graphEdge,edgePlus]
  rw [← h,actualCurveBouquet_on_edge]
theorem actual_upper_loop_petal (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (upperClosed c hc.le t)=petalMk (1,loopSpeed t) := by
  unfold upperClosed
  rw [Path.trans_apply]
  split_ifs with ht
  · unfold upperPath
    rw [Path.trans_apply]
    split_ifs with hu
    · change actualCurveBouquetEquiv c hc (horizontal c hc.le _)=_
      rw [curveEquiv_horizontal_center]
      symm
      apply (petalMk_eq_center _).mpr
      right; left
      apply Subtype.ext
      change min (max (2*(t:ℝ)-1/2) 0) 1=0
      change (2*(t:ℝ))≤1/2 at hu
      rw [max_eq_right (by linarith),min_eq_left zero_le_one]
    · change actualCurveBouquetEquiv c hc (up c hc.le _)=_
      rw [curveEquiv_up]
      congr 1
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change (2*(2*(t:ℝ))-1)/2=min (max (2*(t:ℝ)-1/2) 0) 1
      change ¬ (2*(t:ℝ))≤1/2 at hu
      rw [max_eq_left (by linarith),min_eq_left (by linarith)]
      ring
  · change actualCurveBouquetEquiv c hc (flip c (upperPath c hc.le (unitInterval.symm _)))=_
    unfold upperPath
    rw [Path.trans_apply]
    split_ifs with hu
    · change actualCurveBouquetEquiv c hc (flip c (horizontal c hc.le _))=_
      rw [curveEquiv_flip_horizontal_center]
      symm
      apply (petalMk_eq_center _).mpr
      right; right
      apply Subtype.ext
      change min (max (2*(t:ℝ)-1/2) 0) 1=1
      change 1-(2*(t:ℝ)-1)≤1/2 at hu
      rw [max_eq_left (by linarith),min_eq_right (by linarith)]
    · change actualCurveBouquetEquiv c hc (flip c (up c hc.le _))=_
      rw [curveEquiv_flip_up]
      congr 1
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change 1-(2*(1-(2*(t:ℝ)-1))-1)/2=min (max (2*(t:ℝ)-1/2) 0) 1
      change ¬ 1-(2*(t:ℝ)-1)≤1/2 at hu
      rw [max_eq_left (by linarith),min_eq_left (by linarith)]
      ring
#print axioms actual_upper_loop_petal
end ThomasYauProjection
end
