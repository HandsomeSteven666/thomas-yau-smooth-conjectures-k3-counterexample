import EllipticVertexStars
open scoped Topology
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

/-- The dual graph restricted to the actual star of one branch vertex is
connected. It uses the true punctured chart and excludes closures of all
edges/faces not incident with this vertex. -/
theorem actual_vertex_star_connected_labels (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (v : Fin 4) {A : Type*} (u : FaceLabel→A)
    (hu : ∀ e : EdgeLabel, edgeIncidentVertex e v →
      u (edgeLeftFace e)=u (edgeRightFace c s hc hs e)) :
    ∀ f g : FaceLabel, v≠faceBaseLabel f → v≠faceBaseLabel g → u f=u g := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  let X := OnePoint (Scaled c s)
  let p := actualVertexPoint c s v
  have hp : p∈actualVertices c s := by
    rw [← actualVertexPoint_range c s hc.1 hs]
    exact ⟨v,rfl⟩
  let badF : Set X := ⋃ j : {j : FaceLabel // v=faceBaseLabel j}, range (facePoint c s hc hs j.val)
  let badE : Set X := ⋃ e : {e : EdgeLabel // ¬ edgeIncidentVertex e v}, range (liftedEdgePoint c s hc hs e.val)
  let W := (badF∪badE)ᶜ
  have hF : IsClosed badF := isClosed_iUnion_of_finite (fun j => (isCompact_range (facePoint_cont c s hc hs j.val)).isClosed)
  have hE : IsClosed badE := isClosed_iUnion_of_finite (fun e => (isCompact_range (liftedEdgePoint_cont c s hc hs e.val)).isClosed)
  have hW : IsOpen W := (hF.union hE).isOpen_compl
  have hpW : p∈W := by
    rintro (h|h)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp h
      exact (vertex_in_face_iff c s hc hs j.val v).mp hj j.property
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      exact e.property ((vertex_in_edge_iff c s hc hs e.val v).mp he)
  obtain ⟨N,hN,hpN,hNv,hNconn,hNW⟩ := actual_vertex_punctured_neighbourhood_in c s hc hs p hp W hW hpW
  let S := N \ {p}
  have hSreg : S⊆(actualVertices c s)ᶜ := by
    intro z hz hv
    exact hz.2 (hNv ▸ ⟨hz.1,hv⟩)
  have hSedge (z : X) (hz : z∈S) (e : EdgeLabel) (he : z∈openEdgeCell c s hc hs e) :
      edgeIncidentVertex e v := by
    by_contra hn
    have hh : z∈badE := by
      rcases he with ⟨t,ht,rfl⟩
      exact mem_iUnion.mpr ⟨⟨e,hn⟩,t,rfl⟩
    exact hNW hz.1 (Or.inr hh)
  intro f g hf hg
  by_contra hfg
  let P : Set X := ⋃ j : {j : FaceLabel // u j=u f}, range (facePoint c s hc hs j.val)
  let Q : Set X := ⋃ j : {j : FaceLabel // u j≠u f}, range (facePoint c s hc hs j.val)
  have hP : IsClosed P := isClosed_iUnion_of_finite (fun j => (isCompact_range (facePoint_cont c s hc hs j.val)).isClosed)
  have hQ : IsClosed Q := isClosed_iUnion_of_finite (fun j => (isCompact_range (facePoint_cont c s hc hs j.val)).isClosed)
  have hcov : P∪Q=univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    have hz : z∈⋃ j : FaceLabel,range (facePoint c s hc hs j) := by rw [actual_closed_faces_cover]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_cases he : u j=u f
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  have hdis (z : X) (hz : z∈S) (hp : z∈P) (hq : z∈Q) : False := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    have hij : i.val≠j.val := fun h => j.property (h ▸ i.property)
    obtain ⟨e,he,hi',hj'⟩ := regular_face_intersection_incident_edge c s hc hs i.val j.val hij z hi hj (hSreg hz)
    have hEq := hu e (hSedge z hz e he)
    have hh : u i.val=u j.val := by
      rcases hi' with h|h <;> rcases hj' with k|k <;> rw [h,k] <;> first | rfl | exact hEq | exact hEq.symm
    exact j.property (hh.symm.trans i.property)
  have hcov' : S⊆Qᶜ∪Pᶜ := by
    intro z hz
    by_cases hq : z∈Q
    · exact Or.inr (fun hp => hdis z hz hp hq)
    · exact Or.inl hq
  have hpf : p∈closure (openFaceCell c s hc hs f) := by
    rw [actual_open_face_closure]
    exact (vertex_in_face_iff c s hc hs f v).mpr hf
  have hpg : p∈closure (openFaceCell c s hc hs g) := by
    rw [actual_open_face_closure]
    exact (vertex_in_face_iff c s hc hs g v).mpr hg
  obtain ⟨x,hxN,hx⟩ := (_root_.mem_closure_iff.mp hpf) N hN hpN
  obtain ⟨y,hyN,hy⟩ := (_root_.mem_closure_iff.mp hpg) N hN hpN
  have hxS : x∈S := ⟨hxN,fun h => hx.2 (Or.inl (h.symm ▸ hp))⟩
  have hyS : y∈S := ⟨hyN,fun h => hy.2 (Or.inl (h.symm ▸ hp))⟩
  have hxP : x∈P := mem_iUnion.mpr ⟨⟨f,rfl⟩,hx.1⟩
  have hyQ : y∈Q := mem_iUnion.mpr ⟨⟨g,Ne.symm hfg⟩,hy.1⟩
  obtain ⟨z,_,hzQ,hzP⟩ := hNconn.isPreconnected Qᶜ Pᶜ hQ.isOpen_compl hP.isOpen_compl hcov'
    ⟨x,hxS,fun h => hdis x hxS hxP h⟩
    ⟨y,hyS,fun h => hdis y hyS h hyQ⟩
  have hz : z∈P∪Q := by rw [hcov]; trivial
  exact hz.elim hzP hzQ

#print axioms actual_vertex_star_connected_labels
end ThomasYauInner
