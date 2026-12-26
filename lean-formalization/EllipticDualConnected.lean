import EllipticPuncturedConnected
open scoped Topology
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem closed_edge_regular_open (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (e : EdgeLabel) (z : OnePoint (Scaled c s))
    (hz : z∈range (liftedEdgePoint c s hc hs e)) (hn : z∉actualVertices c s) :
    z∈openEdgeCell c s hc hs e := by
  rw [← actual_open_edge_closure,edge_closure_exact] at hz
  rcases hz with h|h
  · exact h
  · rcases h with rfl|rfl
    · exact False.elim (hn (liftedEdgePoint_endpoints_vertices c s hc hs e).1)
    · exact False.elim (hn (liftedEdgePoint_endpoints_vertices c s hc hs e).2)

theorem regular_face_intersection_adjacent_equal (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {A : Type*} (u : FaceLabel→A)
    (hu : ∀ e : EdgeLabel,u (edgeLeftFace e)=u (edgeRightFace c s hc hs e))
    (f g : FaceLabel) (z : OnePoint (Scaled c s))
    (hf : z∈range (facePoint c s hc hs f)) (hg : z∈range (facePoint c s hc hs g))
    (hz : z∉actualVertices c s) : u f=u g := by
  by_cases hfg : f=g
  · rw [hfg]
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
  have he : e=e' := by
    by_contra hn
    exact Set.disjoint_left.mp (actual_open_edges_disjoint c s hc hs e e' hn)
      (closed_edge_regular_open c s hc hs e z hl hz)
      (closed_edge_regular_open c s hc hs e' z hm hz)
  have hf' : f=edgeLeftFace e ∨ f=edgeRightFace c s hc hs e := selected_edge_incident c s hc hs f l
  have hg' : g=edgeLeftFace e ∨ g=edgeRightFace c s hc hs e := he.symm ▸ selected_edge_incident c s hc hs g m
  rcases hf' with h|h <;> rcases hg' with j|j <;> rw [h,j] <;> first | rfl | exact hu e | exact (hu e).symm

/-- A face labelling constant on every actual sheet-paired edge is globally
constant; hence the actual dual adjacency graph has only one component.
The proof uses the actual punctured surface, not assumed combinatorial signs. -/
theorem actual_dual_connected_labels (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {A : Type*} (u : FaceLabel→A)
    (hu : ∀ e : EdgeLabel,u (edgeLeftFace e)=u (edgeRightFace c s hc hs e)) :
    ∀ f g : FaceLabel,u f=u g := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  intro f g
  by_contra hfg
  let P := ⋃ h : {j : FaceLabel // u j=u f}, range (facePoint c s hc hs h.val)
  let Q := ⋃ h : {j : FaceLabel // u j≠u f}, range (facePoint c s hc hs h.val)
  have hP : IsClosed P := isClosed_iUnion_of_finite (fun h => (isCompact_range (facePoint_cont c s hc hs h.val)).isClosed)
  have hQ : IsClosed Q := isClosed_iUnion_of_finite (fun h => (isCompact_range (facePoint_cont c s hc hs h.val)).isClosed)
  have hcov : P∪Q=univ := by
    apply eq_univ_iff_forall.mpr
    intro z
    have hz : z∈⋃ j : FaceLabel,range (facePoint c s hc hs j) := by rw [actual_closed_faces_cover]; trivial
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    by_cases he : u j=u f
    · exact Or.inl (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  have hdis (z : OnePoint (Scaled c s)) (hz : z∉actualVertices c s) (hp : z∈P) (hq : z∈Q) : False := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp hp
    obtain ⟨j,hj⟩ := mem_iUnion.mp hq
    have he := regular_face_intersection_adjacent_equal c s hc hs u hu i.val j.val z hi hj hz
    exact j.property (he.symm.trans i.property)
  have hcov' : (actualVertices c s)ᶜ⊆Qᶜ∪Pᶜ := by
    intro z hz
    by_cases hq : z∈Q
    · exact Or.inr (fun hp => hdis z hz hp hq)
    · exact Or.inl hq
  obtain ⟨x,hx⟩ := actual_open_face_nonempty c s hc hs f
  obtain ⟨y,hy⟩ := actual_open_face_nonempty c s hc hs g
  have hxv : x∉actualVertices c s := fun h => hx.2 (Or.inl h)
  have hyv : y∉actualVertices c s := fun h => hy.2 (Or.inl h)
  have hxP : x∈P := mem_iUnion.mpr ⟨⟨f,rfl⟩,hx.1⟩
  have hyQ : y∈Q := mem_iUnion.mpr ⟨⟨g,Ne.symm hfg⟩,hy.1⟩
  obtain ⟨z,_,hzQ,hzP⟩ := actual_punctured_preconnected c s hc hs Qᶜ Pᶜ hQ.isOpen_compl hP.isOpen_compl hcov'
    ⟨x,hxv,fun h => hdis x hxv hxP h⟩
    ⟨y,hyv,fun h => hdis y hyv h hyQ⟩
  have hz : z∈P∪Q := by rw [hcov]; trivial
  exact hz.elim hzP hzQ

theorem cellularD2_kernel_constants (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (u : FaceChain) :
    cellularD2 c s hc hs u=0 ↔ ∃ a : ℤ, u=fun _ => a := by
  rw [cellularD2_kernel_iff_adjacent_equal]
  constructor
  · intro h
    refine ⟨u (none,false),funext (fun f => actual_dual_connected_labels c s hc hs u h f (none,false))⟩
  · rintro ⟨a,rfl⟩ e; rfl

#print axioms actual_dual_connected_labels
#print axioms cellularD2_kernel_constants
end ThomasYauInner
