import GraphCurveEquiv
import ScaledPeriodExactness
import AnnulusLocalPatch
open scoped Topology
noncomputable section
open Set Metric
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem box_norm_bound (c : ℝ) (hc : c∈Icc (0:ℝ) 1) (x : ℂ) (hx : x∈Box c) :
    ‖x‖≤2 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [Complex.sq_norm,Complex.normSq_apply]
  obtain ⟨h1,h2,h3,h4⟩ := hx
  have h5 : -1≤x.re := by linarith [hc.2]
  have h6 : x.re^2≤1 := by nlinarith [mul_nonneg (show 0≤x.re+1 by linarith) (show 0≤1-x.re by linarith)]
  have h7 : x.im^2≤1 := by nlinarith [mul_nonneg (show 0≤x.im+1 by linarith) (show 0≤1-x.im by linarith)]
  nlinarith

theorem boxHom_norm_nonincrease (c : ℝ) (hc : 0≤c) (t : unitInterval) (x : ℂ) :
    ‖boxHom c t x‖≤‖x‖ := by
  have h0 : (0:ℂ)∈Box c := by simp [Box,hc]
  have hcl := (clampBox_relative c x 0 h0).2
  simp only [sub_zero,← Complex.sq_norm] at hcl
  have hc' : ‖clampBox c x‖≤‖x‖ := le_of_sq_le_sq hcl (norm_nonneg x)
  unfold boxHom
  calc
    _ ≤ ‖((1-(t:ℝ):ℝ):ℂ)*x‖+‖(t:ℂ)*clampBox c x‖ := norm_add_le _ _
    _ ≤ ‖x‖ := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr t.property.2),abs_of_nonneg t.property.1]
      nlinarith [mul_le_mul_of_nonneg_left hc' t.property.1]

theorem box_in_disk (c B : ℝ) (hc : c∈Icc (0:ℝ) 1) (hB : 2≤B) :
    Box c⊆Metric.closedBall (0:ℂ) B := fun x hx =>
  Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (box_norm_bound c hc x hx).trans hB)

def diskBoxRetract (c B : ℝ) (hc : 0≤c) : C(Over c (Metric.closedBall 0 B),Over c (Box c)) :=
  (boxRetract c hc).comp ⟨Subtype.val,continuous_subtype_val⟩
def diskBoxIncl (c B : ℝ) (hc : c∈Icc (0:ℝ) 1) (hB : 2≤B) :
    C(Over c (Box c),Over c (Metric.closedBall 0 B)) :=
  ⟨fun p => ⟨p.val,box_in_disk c B hc hB p.property⟩,continuous_subtype_val.subtype_mk _⟩

def diskBoxHom (c B : ℝ) (hc : c∈Icc (0:ℝ) 1) (t : unitInterval × Over c (Metric.closedBall 0 B)) :
    Over c (Metric.closedBall 0 B) :=
  ⟨boxLift c hc.1 (t.1,t.2.val),by
    change boxHom c t.1 t.2.val.val.1∈Metric.closedBall (0:ℂ) B
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (boxHom_norm_nonincrease c hc.1 t.1 t.2.val.val.1).trans
      (by simpa [Metric.mem_closedBall,dist_zero_right] using t.2.property)⟩

theorem diskBoxHom_cont (c B : ℝ) (hc : c∈Icc (0:ℝ) 1) : Continuous (diskBoxHom c B hc) :=
  ((boxLift_cont c hc.1).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _

def diskBoxStrong (c B : ℝ) (hc : c∈Icc (0:ℝ) 1) (hB : 2≤B) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Over c (Metric.closedBall 0 B)))
      ((diskBoxIncl c B hc hB).comp (diskBoxRetract c B hc.1))
      {p : Over c (Metric.closedBall 0 B) | p.val.val.1∈Box c} where
  toFun := diskBoxHom c B hc
  continuous_toFun := diskBoxHom_cont c B hc
  map_zero_left p := Subtype.ext (boxLift_origin c hc.1 p.val)
  map_one_left _ := rfl
  prop' t p hp := Subtype.ext (boxLift_fixed c hc.1 p.val hp t)

def diskBoxEquiv (c B : ℝ) (hc : c∈Icc (0:ℝ) 1) (hB : 2≤B) :
    ContinuousMap.HomotopyEquiv (Over c (Metric.closedBall 0 B)) (Over c (Box c)) where
  toFun := diskBoxRetract c B hc.1
  invFun := diskBoxIncl c B hc hB
  left_inv := ⟨(diskBoxStrong c B hc hB).toHomotopy.symm⟩
  right_inv := by
    have h : (diskBoxRetract c B hc.1).comp (diskBoxIncl c B hc hB)=ContinuousMap.id (Over c (Box c)) :=
      ContinuousMap.ext (boxRetract_left_inv c hc.1)
    rw [h]

def boxTreeEquiv (c : ℝ) (hc : 0≤c) : ContinuousMap.HomotopyEquiv (Over c (Box c)) (Over c (Tree c)) where
  toFun := treeRetract c hc
  invFun := treeIncl c
  left_inv := ⟨(actual_tree_strong_homotopy c hc).toHomotopy.symm⟩
  right_inv := by
    have h : (treeRetract c hc).comp (treeIncl c)=ContinuousMap.id (Over c (Tree c)) :=
      ContinuousMap.ext (treeRetract_left_inv c hc)
    rw [h]

def diskBouquetEquiv (c B : ℝ) (hc : c∈Ioc (0:ℝ) 1) (hB : 2≤B) :
    ContinuousMap.HomotopyEquiv (Over c (Metric.closedBall 0 B)) ActualBouquet :=
  (((diskBoxEquiv c B ⟨hc.1.le,hc.2⟩ hB).trans (boxTreeEquiv c hc.1.le)).trans
    (actualGraphHomeo c hc.1).symm.toHomotopyEquiv).trans thetaBouquetEquiv

#print axioms boxHom_norm_nonincrease
#print axioms diskBoxStrong
#print axioms diskBouquetEquiv
end ThomasYauInner
