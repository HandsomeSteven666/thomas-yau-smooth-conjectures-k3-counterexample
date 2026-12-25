import GraphOldPeriods
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set
theorem conjugate_horizontal (c : ℝ) (hc : 0≤c) (t : unitInterval) :
    conjugate c (horizontal c hc t)=horizontal c hc t := by
  apply Subtype.ext
  simp [conjugate,horizontal]
theorem conjugate_flip (c : ℝ) (p : Curve c) :
    conjugate c (flip c p)=flip c (conjugate c p) := by
  apply Subtype.ext
  simp [conjugate,ThomasYauClosedPaths.flip]
theorem curveEquiv_conj_horizontal_center (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (conjugate c (horizontal c hc.le t))=petalOrigin := by
  rw [conjugate_horizontal,curveEquiv_horizontal_center]
theorem curveEquiv_conj_flip_horizontal_center (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (conjugate c (flip c (horizontal c hc.le t)))=petalOrigin := by
  rw [conjugate_flip,conjugate_horizontal,curveEquiv_flip_horizontal_center]
theorem curveEquiv_conj_up (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (conjugate c (up c hc.le t))=petalMk (thetaParam ((2,false),t)) := by
  have h : graphEdge c hc.le 2 false t=conjugate c (up c hc.le t) := by simp [graphEdge,edgePlus]
  rw [← h,actualCurveBouquet_on_edge]
theorem curveEquiv_conj_flip_up (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (conjugate c (flip c (up c hc.le t)))=petalMk (thetaParam ((2,true),t)) := by
  rw [conjugate_flip]
  have h : graphEdge c hc.le 2 true t=flip c (conjugate c (up c hc.le t)) := by simp [graphEdge,edgePlus]
  rw [← h,actualCurveBouquet_on_edge]
theorem actual_lower_loop_petal (c : ℝ) (hc : 0<c) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (lowerClosed c hc.le t)=petalMk (2,loopSpeed t) := by
  change actualCurveBouquetEquiv c hc (conjugate c (upperClosed c hc.le t))=_
  unfold upperClosed
  rw [Path.trans_apply]
  split_ifs with ht
  · unfold upperPath
    rw [Path.trans_apply]
    split_ifs with hu
    · change actualCurveBouquetEquiv c hc (conjugate c (horizontal c hc.le _))=_
      rw [curveEquiv_conj_horizontal_center]
      symm
      apply (petalMk_eq_center _).mpr
      right; left
      apply Subtype.ext
      change min (max (2*(t:ℝ)-1/2) 0) 1=0
      change (2*(t:ℝ))≤1/2 at hu
      rw [max_eq_right (by linarith),min_eq_left zero_le_one]
    · change actualCurveBouquetEquiv c hc (conjugate c (up c hc.le _))=_
      rw [curveEquiv_conj_up]
      congr 1
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change (2*(2*(t:ℝ))-1)/2=min (max (2*(t:ℝ)-1/2) 0) 1
      change ¬ (2*(t:ℝ))≤1/2 at hu
      rw [max_eq_left (by linarith),min_eq_left (by linarith)]
      ring
  · change actualCurveBouquetEquiv c hc (conjugate c (flip c (upperPath c hc.le (unitInterval.symm _))))=_
    unfold upperPath
    rw [Path.trans_apply]
    split_ifs with hu
    · change actualCurveBouquetEquiv c hc (conjugate c (flip c (horizontal c hc.le _)))=_
      rw [curveEquiv_conj_flip_horizontal_center]
      symm
      apply (petalMk_eq_center _).mpr
      right; right
      apply Subtype.ext
      change min (max (2*(t:ℝ)-1/2) 0) 1=1
      change 1-(2*(t:ℝ)-1)≤1/2 at hu
      rw [max_eq_left (by linarith),min_eq_right (by linarith)]
    · change actualCurveBouquetEquiv c hc (conjugate c (flip c (up c hc.le _)))=_
      rw [curveEquiv_conj_flip_up]
      congr 1
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change 1-(2*(1-(2*(t:ℝ)-1))-1)/2=min (max (2*(t:ℝ)-1/2) 0) 1
      change ¬ 1-(2*(t:ℝ)-1)≤1/2 at hu
      rw [max_eq_left (by linarith),min_eq_left (by linarith)]
      ring
#print axioms actual_lower_loop_petal
end ThomasYauProjection
end
