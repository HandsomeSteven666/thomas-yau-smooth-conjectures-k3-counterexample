import EllipticCellularBoundary
open scoped BigOperators
open Set Classical
noncomputable section
namespace ThomasYauInner

theorem edge_labels_distinct (e : EdgeLabel) : edgeFirstLabel e≠edgeLastLabel e := by
  obtain ⟨a,k,b⟩ := e
  cases a <;> fin_cases k <;> simp [edgeFirstLabel,edgeLastLabel,innerEdgeFirst,innerEdgeLast,
    show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem edgeBoundary_sum (e : EdgeLabel) : ∑ v : Fin 4, edgeBoundary e v=0 := by
  have he (v : Fin 4) : edgeBoundary e v =
      (if v=edgeLastLabel e then (1:ℤ) else 0) - (if v=edgeFirstLabel e then 1 else 0) := by
    by_cases h1 : v=edgeLastLabel e <;> by_cases h2 : v=edgeFirstLabel e <;> simp [edgeBoundary,h1,h2,edge_labels_distinct e,Ne.symm (edge_labels_distinct e)]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp

def vertexAugmentation (w : VertexChain) : ℤ := ∑ v : Fin 4, w v

theorem vertexAugmentation_D1 (u : EdgeChain) : vertexAugmentation (cellularD1 u)=0 := by
  unfold vertexAugmentation cellularD1
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum,edgeBoundary_sum,mul_zero]
  simp

/-- The three edges from the vertex at infinity form an actual spanning star. -/
def starLiftChain (w : VertexChain) : EdgeChain :=
  fun e => if e.1=true ∧ e.2.2=false then w e.2.1.succ else 0

theorem D1_starLiftChain_succ (w : VertexChain) (k : Fin 3) :
    cellularD1 (starLiftChain w) k.succ=w k.succ := by
  unfold cellularD1
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,starLiftChain,edgeBoundary,edgeFirstLabel,edgeLastLabel,Prod.fst,Prod.snd,
    Bool.false_eq_true, Bool.true_eq_false,if_true,if_false,and_false,and_true, false_and,true_and,
    zero_mul,add_zero,zero_add]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,starLiftChain,edgeBoundary,edgeFirstLabel,edgeLastLabel,Prod.fst,Prod.snd,
    Bool.false_eq_true, Bool.true_eq_false,if_true,if_false,and_false,and_true, false_and,true_and,
    zero_mul,add_zero,zero_add]
  simp only [Fin.succ_ne_zero,if_false,Fin.succ_inj,Finset.sum_const_zero,add_zero,mul_ite,mul_one,mul_zero]
  rw [Finset.sum_ite_eq]; simp

theorem D1_starLiftChain_zero (w : VertexChain) (hw : vertexAugmentation w=0) :
    cellularD1 (starLiftChain w)=w := by
  funext v
  refine Fin.cases ?_ (fun k => D1_starLiftChain_succ w k) v
  have he := vertexAugmentation_D1 (starLiftChain w)
  unfold vertexAugmentation at he hw
  rw [Fin.sum_univ_succ] at he hw
  simp_rw [D1_starLiftChain_succ] at he
  linarith

theorem D1_range_augmentation_kernel (w : VertexChain) :
    (∃ u : EdgeChain,cellularD1 u=w) ↔ vertexAugmentation w=0 := by
  constructor
  · rintro ⟨u,rfl⟩
    exact vertexAugmentation_D1 u
  · intro h
    exact ⟨starLiftChain w,D1_starLiftChain_zero w h⟩

def cellularD1Linear : EdgeChain →ₗ[ℤ] VertexChain where
  toFun := cellularD1
  map_add' u w := by
    funext v
    simp [cellularD1,add_mul,Finset.sum_add_distrib]
  map_smul' a u := by
    funext v
    simp only [cellularD1,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

def vertexAugmentationLinear : VertexChain →ₗ[ℤ] ℤ where
  toFun := vertexAugmentation
  map_add' u w := by simp [vertexAugmentation,Finset.sum_add_distrib]
  map_smul' a u := by simp [vertexAugmentation,Finset.mul_sum,smul_eq_mul]

theorem cellularD1Linear_range_eq : LinearMap.range cellularD1Linear = LinearMap.ker vertexAugmentationLinear := by
  ext w
  exact D1_range_augmentation_kernel w

theorem vertexAugmentation_surj : Function.Surjective vertexAugmentationLinear := by
  intro z
  refine ⟨fun v => if v=0 then z else 0,?_⟩
  change (∑ v : Fin 4, if v=0 then z else 0)=z
  rw [Finset.sum_ite_eq']; simp

def cellularH0Equiv : (VertexChain ⧸ LinearMap.range cellularD1Linear) ≃ₗ[ℤ] ℤ := by
  rw [cellularD1Linear_range_eq]
  exact LinearMap.quotKerEquivOfSurjective vertexAugmentationLinear vertexAugmentation_surj

#print axioms D1_range_augmentation_kernel
#print axioms cellularD1Linear_range_eq
#print axioms cellularH0Equiv
end ThomasYauInner
