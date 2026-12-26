import EllipticPeriodicCoverage
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner
set_option maxHeartbeats 3000000
theorem periodic_coord_reverse (x y : ℝ) (hx : x∈Icc (0:ℝ) 2) (hy : y∈Icc (0:ℝ) 2)
    (h : (x : AddCircle (2:ℝ))=(y : AddCircle (2:ℝ))) :
    x-y=0 ∨ x-y=2 ∨ x-y= -2 := by
  have hz : ((x-y : ℝ) : AddCircle (2:ℝ))=0 := by rw [AddCircle.coe_sub,h,sub_self]
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff 2).mp hz
  rw [zsmul_eq_mul] at hn
  have h₁ : (-1:ℤ)≤n := by exact_mod_cast (show (-1:ℝ)≤(n:ℝ) by linarith [hx.1,hy.2])
  have h₂ : n≤(1:ℤ) := by exact_mod_cast (show (n:ℝ)≤1 by linarith [hx.2,hy.1])
  have h' : n= -1 ∨ n=0 ∨ n=1 := by omega
  rcases h' with h'|h'|h' <;> rw [h'] at hn <;> norm_num at hn <;> tauto
theorem gridAffine_mem (f : FaceLabel) (x : triangleSimplex) :
    (gridAffine f x).1∈Icc (0:ℝ) 2 ∧ (gridAffine f x).2∈Icc (0:ℝ) 2 := by
  obtain ⟨a,b⟩ := f
  have h1 := x.property.1
  have h2 := x.property.2.1
  have h3 := x.property.2.2
  cases a with
  | none =>
    cases b <;> simp [gridAffine,gridCorners] <;> constructor <;> constructor <;> linarith
  | some i =>
    fin_cases i <;> cases b <;> simp [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      constructor <;> constructor <;> linarith
end ThomasYauInner
