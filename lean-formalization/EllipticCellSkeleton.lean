import EllipticEdgeCells
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem branchVertex_mem (c s : ℝ) (j : Fin 3) : branchVertex c s j ∈ branchValues c s := by
  fin_cases j <;> simp [branchVertex,branchValues,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem liftedEdgePoint_endpoints_vertices (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    liftedEdgePoint c s hc hs e edgeZero∈actualVertices c s ∧
    liftedEdgePoint c s hc hs e edgeOne∈actualVertices c s := by
  change compactEllipticProjection c s (liftedEdgePoint c s hc hs e edgeZero) ∈ compactBranchSet c s ∧
    compactEllipticProjection c s (liftedEdgePoint c s hc hs e edgeOne) ∈ compactBranchSet c s
  rw [liftedEdgePoint_proj,liftedEdgePoint_proj]
  obtain ⟨a,k,b⟩ := e
  cases a
  · change innerEdgePoint c s k edgeZero∈compactBranchSet c s ∧ innerEdgePoint c s k edgeOne∈compactBranchSet c s
    rw [innerEdgePoint_first,innerEdgePoint_last]
    exact ⟨Or.inl ⟨_,branchVertex_mem c s _,rfl⟩,Or.inl ⟨_,branchVertex_mem c s _,rfl⟩⟩
  · change outerEdgePoint c s hc.1 hs k edgeZero∈compactBranchSet c s ∧ outerEdgePoint c s hc.1 hs k edgeOne∈compactBranchSet c s
    rw [outerEdgePoint_first,outerEdgePoint_last]
    exact ⟨Or.inr rfl,Or.inl ⟨_,branchVertex_mem c s _,rfl⟩⟩

theorem unitInterval_split (t : unitInterval) : t∈unitOpen ∨ t=edgeZero ∨ t=edgeOne := by
  by_cases h₀ : t.val=0
  · exact Or.inr (Or.inl (Subtype.ext h₀))
  by_cases h₁ : t.val=1
  · exact Or.inr (Or.inr (Subtype.ext h₁))
  · exact Or.inl ⟨lt_of_le_of_ne t.property.1 (Ne.symm h₀),lt_of_le_of_ne t.property.2 h₁⟩

theorem edge_closure_exact (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    closure (openEdgeCell c s hc hs e) =
      openEdgeCell c s hc hs e ∪ {liftedEdgePoint c s hc hs e edgeZero,liftedEdgePoint c s hc hs e edgeOne} := by
  rw [actual_open_edge_closure]
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    rcases unitInterval_split t with h|rfl|rfl
    · exact Or.inl ⟨t,h,rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (⟨t,ht,rfl⟩|h)
    · exact ⟨t,rfl⟩
    · rcases h with rfl|rfl
      · exact ⟨edgeZero,rfl⟩
      · exact ⟨edgeOne,rfl⟩

def actualSkeleton (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) : Set (OnePoint (Scaled c s)) :=
  actualVertices c s ∪ ⋃ e : EdgeLabel, openEdgeCell c s hc hs e

theorem actualSkeleton_closed_edges (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    actualSkeleton c s hc hs = actualVertices c s ∪ ⋃ e : EdgeLabel, range (liftedEdgePoint c s hc hs e) := by
  ext p
  constructor
  · rintro (h|h)
    · exact Or.inl h
    · obtain ⟨e,t,ht,rfl⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨e,t,rfl⟩)
  · rintro (h|h)
    · exact Or.inl h
    · obtain ⟨e,t,rfl⟩ := mem_iUnion.mp h
      rcases unitInterval_split t with h|rfl|rfl
      · exact Or.inr (mem_iUnion.mpr ⟨e,t,h,rfl⟩)
      · exact Or.inl (liftedEdgePoint_endpoints_vertices c s hc hs e).1
      · exact Or.inl (liftedEdgePoint_endpoints_vertices c s hc hs e).2

theorem actualSkeleton_of_inner_projection (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i : Fin 3)
    (p : OnePoint (Scaled c s)) (t : unitInterval)
    (hp : compactEllipticProjection c s p=innerEdgePoint c s i t) : p∈actualSkeleton c s hc hs := by
  have hx : p ∈ compactEllipticProjection c s ⁻¹' actualInnerCompact c s := by
    rw [mem_preimage,hp]; exact (innerEdgePoint_mem c s hc.1 hs i t).1
  rw [← innerLifts_cover] at hx
  rw [actualSkeleton_closed_edges]
  right
  rcases hx with ⟨x,h⟩|⟨x,h⟩
  · have he := congrArg (compactEllipticProjection c s) h
    rw [innerLift_projection,hp] at he
    have hxt : x=innerEdgeInput c s hc.1 hs i t := Subtype.ext (OnePoint.coe_injective he)
    subst x
    exact mem_iUnion.mpr ⟨(false,i,true),t,h⟩
  · have he := congrArg (compactEllipticProjection c s) h
    rw [innerLift_projection,hp] at he
    have hxt : x=innerEdgeInput c s hc.1 hs i t := Subtype.ext (OnePoint.coe_injective he)
    subst x
    exact mem_iUnion.mpr ⟨(false,i,false),t,h⟩

theorem actualSkeleton_of_outer_projection (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3)
    (p : OnePoint (Scaled c s)) (t : unitInterval)
    (hp : compactEllipticProjection c s p=outerEdgePoint c s hc.1 hs k t) : p∈actualSkeleton c s hc hs := by
  let i := outerEdgeLeft k
  let j := outerEdgeRight k
  have hm := (outerEdgePoint_mem c s hc.1 hs i j k (outerEdgeLeft_ne_right _) (outerEdgeLeft_ne _) (outerEdgeRight_ne _) t).1
  have hx : p ∈ compactEllipticProjection c s ⁻¹' actualOuterCompact c s i := by
    rw [mem_preimage,hp]; exact hm
  rw [← exteriorLifts_cover] at hx
  rw [actualSkeleton_closed_edges]
  right
  rcases hx with ⟨x,h⟩|⟨x,h⟩
  · have he := congrArg (compactEllipticProjection c s) h
    rw [exteriorLift_projection,hp] at he
    have hxt : x=⟨outerEdgePoint c s hc.1 hs k t,hm⟩ := Subtype.ext he
    subst x
    exact mem_iUnion.mpr ⟨(true,k,true),t,h⟩
  · have he := congrArg (compactEllipticProjection c s) h
    rw [exteriorLift_projection,hp] at he
    have hxt : x=⟨outerEdgePoint c s hc.1 hs k t,hm⟩ := Subtype.ext he
    subst x
    exact mem_iUnion.mpr ⟨(true,k,false),t,h⟩

#print axioms edge_closure_exact
#print axioms actualSkeleton_closed_edges
#print axioms actualSkeleton_of_inner_projection
#print axioms actualSkeleton_of_outer_projection
end ThomasYauInner
