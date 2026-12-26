import EllipticCellularH1Rank
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def edgeIncidentVertex (e : EdgeLabel) (v : Fin 4) : Prop :=
  v=edgeFirstLabel e ∨ v=edgeLastLabel e

theorem vertex_in_edge_iff (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (e : EdgeLabel) (v : Fin 4) :
    actualVertexPoint c s v∈range (liftedEdgePoint c s hc hs e) ↔ edgeIncidentVertex e v := by
  have hv : actualVertexPoint c s v∈actualVertices c s := by
    rw [← actualVertexPoint_range c s hc.1 hs]
    exact ⟨v,rfl⟩
  constructor
  · intro h
    rw [← actual_open_edge_closure,edge_closure_exact] at h
    rcases h with h|h
    · exact False.elim (Set.disjoint_left.mp (actual_open_edge_avoids_vertices c s hc hs e) h hv)
    · rcases h with h|h
      · left
        rw [liftedEdge_first_actualVertex] at h
        exact actualVertexPoint_injective c s hc.1 hs h
      · right
        rw [liftedEdge_last_actualVertex] at h
        exact actualVertexPoint_injective c s hc.1 hs h
  · rintro (rfl|rfl)
    · exact ⟨edgeZero,liftedEdge_first_actualVertex c s hc hs e⟩
    · exact ⟨edgeOne,liftedEdge_last_actualVertex c s hc hs e⟩

theorem base_vertex_in_face_iff (a : Option (Fin 3)) (v : Fin 4) :
    (∃ l : Fin 3, edgeIncidentVertex (faceBoundaryBaseEdge a l) v) ↔ v≠faceBaseLabel (a,false) := by
  cases a with
  | none => fin_cases v <;> unfold edgeIncidentVertex <;> decide
  | some i => fin_cases i <;> fin_cases v <;> unfold edgeIncidentVertex <;> decide

theorem vertex_in_face_iff (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (v : Fin 4) :
    actualVertexPoint c s v∈range (facePoint c s hc hs f) ↔ v≠faceBaseLabel f := by
  have hv : actualVertexPoint c s v∈actualVertices c s := by
    rw [← actualVertexPoint_range c s hc.1 hs]
    exact ⟨v,rfl⟩
  constructor
  · intro h
    have hh : actualVertexPoint c s v∈closure (openFaceCell c s hc hs f) \ openFaceCell c s hc hs f := by
      rw [actual_open_face_closure]
      exact ⟨h,fun h' => h'.2 (Or.inl hv)⟩
    rw [face_boundary_is_three_edges] at hh
    obtain ⟨l,hl⟩ := mem_iUnion.mp hh
    have he := (vertex_in_edge_iff c s hc hs (faceBoundaryEdge c s hc hs f l) v).mp hl
    unfold edgeIncidentVertex at he
    rw [selected_edge_first_base,selected_edge_last_base] at he
    exact (base_vertex_in_face_iff f.1 v).mp ⟨l,he⟩
  · intro h
    obtain ⟨l,hl⟩ := (base_vertex_in_face_iff f.1 v).mpr h
    have he : edgeIncidentVertex (faceBoundaryEdge c s hc hs f l) v := by
      unfold edgeIncidentVertex at *
      rwa [selected_edge_first_base,selected_edge_last_base]
    exact selected_boundary_edge_attached c s hc hs f l ((vertex_in_edge_iff c s hc hs _ v).mpr he)

theorem edgeIncident_faceLeft (e : EdgeLabel) (v : Fin 4) (hv : edgeIncidentVertex e v) :
    v≠faceBaseLabel (edgeLeftFace e) := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · change v≠(0:Fin 4)
    change v=(innerEdgeFirst k).succ ∨ v=(innerEdgeLast k).succ at hv
    rcases hv with rfl|rfl <;> exact Fin.succ_ne_zero _
  · change v≠(outerEdgeLeft k).succ
    change v=0 ∨ v=k.succ at hv
    rcases hv with rfl|rfl
    · exact Ne.symm (Fin.succ_ne_zero _)
    · exact fun h => outerEdgeLeft_ne k (Fin.succ_inj.mp h.symm)

theorem edgeIncident_faceRight (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (e : EdgeLabel) (v : Fin 4) (hv : edgeIncidentVertex e v) :
    v≠faceBaseLabel (edgeRightFace c s hc hs e) := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · change v≠k.succ
    change v=(innerEdgeFirst k).succ ∨ v=(innerEdgeLast k).succ at hv
    rcases hv with rfl|rfl <;> fin_cases k <;> decide
  · change v≠(outerEdgeRight k).succ
    change v=0 ∨ v=k.succ at hv
    rcases hv with rfl|rfl
    · exact Ne.symm (Fin.succ_ne_zero _)
    · exact fun h => outerEdgeRight_ne k (Fin.succ_inj.mp h.symm)

theorem regular_face_intersection_incident_edge (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f g : FaceLabel) (hfg : f≠g) (z : OnePoint (Scaled c s))
    (hf : z∈range (facePoint c s hc hs f)) (hg : z∈range (facePoint c s hc hs g))
    (hz : z∉actualVertices c s) :
    ∃ e : EdgeLabel, z∈openEdgeCell c s hc hs e ∧
      (f=edgeLeftFace e ∨ f=edgeRightFace c s hc hs e) ∧
      (g=edgeLeftFace e ∨ g=edgeRightFace c s hc hs e) := by
  obtain ⟨x,hx⟩ := hf
  obtain ⟨y,hy⟩ := hg
  have hsk : z∈actualSkeleton c s hc hs :=
    hx ▸ distinct_face_collision_skeleton c s hc hs f g hfg x y (hx.trans hy.symm)
  have hbf : z∈closure (openFaceCell c s hc hs f) \ openFaceCell c s hc hs f := by
    rw [actual_open_face_closure]
    exact ⟨⟨x,hx⟩,fun h => h.2 hsk⟩
  have hbg : z∈closure (openFaceCell c s hc hs g) \ openFaceCell c s hc hs g := by
    rw [actual_open_face_closure]
    exact ⟨⟨y,hy⟩,fun h => h.2 hsk⟩
  rw [face_boundary_is_three_edges] at hbf hbg
  obtain ⟨l,hl⟩ := mem_iUnion.mp hbf
  obtain ⟨m,hm⟩ := mem_iUnion.mp hbg
  let e := faceBoundaryEdge c s hc hs f l
  let e' := faceBoundaryEdge c s hc hs g m
  have h1 := closed_edge_regular_open c s hc hs e z hl hz
  have h2 := closed_edge_regular_open c s hc hs e' z hm hz
  have he : e=e' := by
    by_contra hn
    exact Set.disjoint_left.mp (actual_open_edges_disjoint c s hc hs e e' hn) h1 h2
  exact ⟨e,h1,selected_edge_incident c s hc hs f l,he.symm ▸ selected_edge_incident c s hc hs g m⟩

#print axioms vertex_in_edge_iff
#print axioms vertex_in_face_iff
#print axioms regular_face_intersection_incident_edge
end ThomasYauInner
