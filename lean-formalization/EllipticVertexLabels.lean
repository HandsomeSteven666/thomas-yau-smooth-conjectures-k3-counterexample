import EllipticActualIncidence
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem baseVertexPoint_mem (c s : ℝ) (v : Fin 4) : baseVertexPoint c s v∈compactBranchSet c s := by
  by_cases h : v=0
  · simp [baseVertexPoint,h,compactBranchSet]
  · rw [baseVertexPoint,dif_neg h]
    exact Or.inl ⟨_,branchVertex_mem c s _,rfl⟩

theorem baseVertexPoint_injective (c s : ℝ) (hc : 0<c) (hs : s≠0) :
    Function.Injective (baseVertexPoint c s) := by
  intro i j h
  by_cases hi : i=0
  · subst i
    by_contra hj
    simp [baseVertexPoint,Ne.symm hj] at h
  by_cases hj : j=0
  · subst j
    simp [baseVertexPoint,hi] at h
  rw [baseVertexPoint,dif_neg hi,baseVertexPoint,dif_neg hj] at h
  have he := OnePoint.coe_injective h
  have hb := congrArg (actualBaryCoord c s (i.pred hi)) he
  rw [actualBaryCoord_vertex c s hc hs,actualBaryCoord_vertex c s hc hs] at hb
  simp only [if_pos rfl] at hb
  have hp : i.pred hi=j.pred hj := by
    by_cases hh : i.pred hi=j.pred hj
    · exact hh
    · simp [hh] at hb
  rw [← Fin.succ_pred i hi,← Fin.succ_pred j hj,hp]

def actualVertexPoint (c s : ℝ) (v : Fin 4) : OnePoint (Scaled c s) :=
  Classical.choose (compactEllipticProjection_surj c s (baseVertexPoint c s v))

theorem actualVertexPoint_proj (c s : ℝ) (v : Fin 4) :
    compactEllipticProjection c s (actualVertexPoint c s v)=baseVertexPoint c s v :=
  Classical.choose_spec (compactEllipticProjection_surj c s (baseVertexPoint c s v))

theorem branch_lifts_unique (c s : ℝ) (z w : OnePoint (Scaled c s))
    (h : compactEllipticProjection c s z=compactEllipticProjection c s w)
    (hb : compactEllipticProjection c s z∈compactBranchSet c s) : z=w := by
  have hf := fiberProjected_card c s (compactEllipticProjection c s z)
  rw [if_pos hb,ncard_eq_one] at hf
  obtain ⟨a,ha⟩ := hf
  have hz : z∈fiberProjected c s (compactEllipticProjection c s z) := rfl
  have hw : w∈fiberProjected c s (compactEllipticProjection c s z) := h.symm
  rw [ha,mem_singleton_iff] at hz hw
  exact hz.trans hw.symm

theorem actualVertexPoint_injective (c s : ℝ) (hc : 0<c) (hs : s≠0) :
    Function.Injective (actualVertexPoint c s) := by
  intro i j he
  have h := congrArg (compactEllipticProjection c s) he
  rw [actualVertexPoint_proj,actualVertexPoint_proj] at h
  exact baseVertexPoint_injective c s hc hs h

theorem actualVertexPoint_range (c s : ℝ) (hc : 0<c) (hs : s≠0) :
    range (actualVertexPoint c s)=actualVertices c s := by
  have hsub : range (actualVertexPoint c s) ⊆ actualVertices c s := by
    rintro z ⟨v,rfl⟩
    change compactEllipticProjection c s (actualVertexPoint c s v)∈compactBranchSet c s
    rw [actualVertexPoint_proj]; exact baseVertexPoint_mem c s v
  have hcard : (range (actualVertexPoint c s)).ncard=4 := by
    rw [← image_univ,ncard_image_of_injective _ (actualVertexPoint_injective c s hc hs),Set.ncard_univ,Nat.card_eq_fintype_card]
    decide
  have hfin := finite_of_ncard_ne_zero (show (actualVertices c s).ncard≠0 by rw [actualVertices_four c s hs]; decide)
  exact eq_of_subset_of_ncard_le hsub (by rw [hcard,actualVertices_four c s hs]) hfin

def actualVertexEquiv (c s : ℝ) (hc : 0<c) (hs : s≠0) : Fin 4 ≃ actualVertices c s := by
  let f : Fin 4 → actualVertices c s := fun v => ⟨actualVertexPoint c s v,by
    rw [← actualVertexPoint_range c s hc hs]; exact ⟨v,rfl⟩⟩
  have hi : Function.Injective f := fun _ _ h => actualVertexPoint_injective c s hc hs (congrArg Subtype.val h)
  have hsur : Function.Surjective f := by
    rintro ⟨z,hz⟩
    rw [← actualVertexPoint_range c s hc hs] at hz
    obtain ⟨v,hv⟩ := hz
    exact ⟨v,Subtype.ext hv⟩
  exact Equiv.ofBijective f ⟨hi,hsur⟩

theorem liftedEdge_first_actualVertex (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    liftedEdgePoint c s hc hs e edgeZero=actualVertexPoint c s (edgeFirstLabel e) := by
  apply branch_lifts_unique c s
  · rw [liftedEdge_first_proj,actualVertexPoint_proj]
  · exact (liftedEdgePoint_endpoints_vertices c s hc hs e).1

theorem liftedEdge_last_actualVertex (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    liftedEdgePoint c s hc hs e edgeOne=actualVertexPoint c s (edgeLastLabel e) := by
  apply branch_lifts_unique c s
  · rw [liftedEdge_last_proj,actualVertexPoint_proj]
  · exact (liftedEdgePoint_endpoints_vertices c s hc hs e).2

#print axioms actualVertexEquiv
#print axioms liftedEdge_first_actualVertex
#print axioms liftedEdge_last_actualVertex
end ThomasYauInner
