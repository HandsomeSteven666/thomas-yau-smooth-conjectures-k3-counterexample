import EllipticStandardDisk
import Mathlib.Topology.CWComplex.Classical.Basic
open scoped Topology
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def realBallToInterval : closedBall (0:ℝ) 1 ≃ₜ unitInterval where
  toFun x := ⟨(x.val+1)/2,by
    have hh : |x.val|≤1 := by have hx := x.property; rw [mem_closedBall,Real.dist_eq,sub_zero] at hx; exact hx
    have h := abs_le.mp hh
    exact ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  invFun t := ⟨2*t.val-1,by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    exact ⟨by linarith [t.property.1],by linarith [t.property.2]⟩⟩
  left_inv x := by apply Subtype.ext; change 2*((x.val+1)/2)-1=x.val; ring
  right_inv t := by apply Subtype.ext; change ((2*t.val-1)+1)/2=t.val; ring
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.add continuous_const).div_const 2
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).sub continuous_const

def finOneBallToInterval : closedBall (0:Fin 1→ℝ) 1 ≃ₜ unitInterval := by
  let H := IsometryEquiv.funUnique (Fin 1) ℝ
  have he (x : Fin 1→ℝ) : x∈closedBall (0:Fin 1→ℝ) 1 ↔ H x∈closedBall (0:ℝ) 1 := by
    change dist x 0≤1 ↔ dist (H x) 0≤1
    have hz : H 0=0 := rfl
    rw [← hz,H.isometry.dist_eq]
  exact (H.toHomeomorph.subtype he).trans realBallToInterval

theorem finOneBallToInterval_open (x : closedBall (0:Fin 1→ℝ) 1) :
    x.val∈ball (0:Fin 1→ℝ) 1 ↔ finOneBallToInterval x∈unitOpen := by
  let H := IsometryEquiv.funUnique (Fin 1) ℝ
  have hz : H 0=0 := rfl
  have hh : x.val∈ball (0:Fin 1→ℝ) 1 ↔ H x.val∈ball (0:ℝ) 1 := by
    change dist x.val 0<1 ↔ dist (H x.val) 0<1
    rw [← hz,H.isometry.dist_eq]
  rw [hh,mem_ball,Real.dist_eq,sub_zero,abs_lt]
  change -1 < H x.val ∧ H x.val < 1 ↔
    0<(H x.val+1)/2 ∧ (H x.val+1)/2<1
  constructor <;> intro h <;> exact ⟨by linarith [h.1],by linarith [h.2]⟩

def zeroBallToVertex {X : Type*} [TopologicalSpace X] (v : X) :
    closedBall (0:Fin 0→ℝ) 1 ≃ₜ ({v}:Set X) where
  toFun _ := ⟨v,rfl⟩
  invFun _ := ⟨0,by simp⟩
  left_inv _ := Subsingleton.elim _ _
  right_inv x := Subtype.ext x.property.symm
  continuous_toFun := continuous_const
  continuous_invFun := continuous_const

structure StandardCellModel (X : Type*) [TopologicalSpace X] (n : ℕ) where
  closedCell : Set X
  openCell : Set X
  H : closedBall (0:Fin n→ℝ) 1 ≃ₜ closedCell
  open_subset : openCell ⊆ closedCell
  interior_iff : ∀ x, x.val∈ball (0:Fin n→ℝ) 1 ↔ (H x).val∈openCell

namespace StandardCellModel
variable {X : Type*} [TopologicalSpace X] {n : ℕ} (M : StandardCellModel X n)

def forward (x : Fin n→ℝ) : X :=
  if hx : x∈closedBall (0:Fin n→ℝ) 1 then (M.H ⟨x,hx⟩).val else (M.H ⟨0,by simp⟩).val

def backward (y : X) : Fin n→ℝ :=
  if hy : y∈M.closedCell then (M.H.symm ⟨y,hy⟩).val else 0

theorem forward_mem (x : Fin n→ℝ) (hx : x∈closedBall (0:Fin n→ℝ) 1) : M.forward x∈M.closedCell := by
  simp [forward,hx,(M.H ⟨x,hx⟩).property]

theorem forward_open (x : Fin n→ℝ) (hx : x∈ball (0:Fin n→ℝ) 1) : M.forward x∈M.openCell := by
  rw [forward,dif_pos (ball_subset_closedBall hx)]
  exact (M.interior_iff ⟨x,ball_subset_closedBall hx⟩).mp hx

theorem backward_open (y : X) (hy : y∈M.openCell) : M.backward y∈ball (0:Fin n→ℝ) 1 := by
  rw [backward,dif_pos (M.open_subset hy)]
  apply (M.interior_iff (M.H.symm ⟨y,M.open_subset hy⟩)).mpr
  rwa [M.H.apply_symm_apply]

def characteristic : PartialEquiv (Fin n→ℝ) X where
  toFun := M.forward
  invFun := M.backward
  source := ball 0 1
  target := M.openCell
  map_source' x hx := M.forward_open x hx
  map_target' y hy := M.backward_open y hy
  left_inv' x hx := by
    rw [forward,dif_pos (ball_subset_closedBall hx),backward,dif_pos (M.H ⟨x,ball_subset_closedBall hx⟩).property]
    exact congrArg Subtype.val (M.H.symm_apply_apply ⟨x,ball_subset_closedBall hx⟩)
  right_inv' y hy := by
    rw [backward,dif_pos (M.open_subset hy),forward,dif_pos (M.H.symm ⟨y,M.open_subset hy⟩).property]
    exact congrArg Subtype.val (M.H.apply_symm_apply ⟨y,M.open_subset hy⟩)

theorem characteristic_cont : ContinuousOn M.characteristic (closedBall 0 1) := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h := continuous_subtype_val.comp M.H.continuous
  apply h.congr
  intro x
  change (M.H x).val=M.forward x.val
  simp [forward,x.property]

theorem characteristic_inv_cont : ContinuousOn M.characteristic.symm M.characteristic.target := by
  apply continuousOn_iff_continuous_restrict.mpr
  let f : M.openCell → M.closedCell := fun y => ⟨y.val,M.open_subset y.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have h := continuous_subtype_val.comp (M.H.symm.continuous.comp hf)
  apply h.congr
  intro y
  change (M.H.symm (f y)).val=M.backward y.val
  simp [backward,M.open_subset y.property,f]

theorem image_closed : M.characteristic '' closedBall 0 1=M.closedCell := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact M.forward_mem x hx
  · intro hy
    let x := M.H.symm ⟨y,hy⟩
    refine ⟨x.val,x.property,?_⟩
    change M.forward x.val=y
    rw [forward,dif_pos x.property]
    exact congrArg Subtype.val (M.H.apply_symm_apply ⟨y,hy⟩)

theorem image_open : M.characteristic '' ball 0 1=M.openCell := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact M.forward_open x hx
  · intro hy
    exact ⟨M.backward y,M.backward_open y hy,M.characteristic.right_inv hy⟩

theorem sphere_image_boundary : M.characteristic '' sphere 0 1 ⊆ M.closedCell \ M.openCell := by
  rintro y ⟨x,hx,rfl⟩
  have hclosed := sphere_subset_closedBall hx
  refine ⟨M.forward_mem x hclosed,?_⟩
  intro ho
  have hh : (M.H ⟨x,hclosed⟩).val∈M.openCell := by simpa [characteristic,forward,hclosed] using ho
  have hball := (M.interior_iff ⟨x,hclosed⟩).mpr hh
  exact (ne_of_lt hball) hx
end StandardCellModel

#print axioms finOneBallToInterval_open
#print axioms StandardCellModel.characteristic_cont
#print axioms StandardCellModel.image_open
#print axioms StandardCellModel.sphere_image_boundary
end ThomasYauInner
