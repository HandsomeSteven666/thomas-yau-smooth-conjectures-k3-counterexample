import EllipticCWMaps
open scoped Topology
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def actualCell (c s : ℝ) : ℕ → Type
  | 0 => actualVertices c s
  | 1 => EdgeLabel
  | 2 => FaceLabel
  | _+3 => Empty

def actualCellFintype (c s : ℝ) (hs : s≠0) (n : ℕ) : Fintype (actualCell c s n) := by
  rcases n with _|_|_|n
  · exact (finite_of_ncard_ne_zero (by rw [actualVertices_four c s hs]; decide :
      (actualVertices c s).ncard≠0)).fintype
  · exact inferInstanceAs (Fintype EdgeLabel)
  · exact inferInstanceAs (Fintype FaceLabel)
  · exact inferInstanceAs (Fintype Empty)

def actualCellModel (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (n : ℕ) (i : actualCell c s n) :
    StandardCellModel (OnePoint (Scaled c s)) n := by
  rcases n with _|_|_|n
  · exact ⟨{i.val},{i.val},zeroBallToVertex i.val,Subset.rfl,fun x => by
      have hx : x.val=0 := Subsingleton.elim _ _
      simp [hx,zeroBallToVertex]⟩
  · exact ⟨range (liftedEdgePoint c s hc hs i),openEdgeCell c s hc hs i,
      finOneBallToInterval.trans (actualClosedEdgeHomeo c s hc hs i),
      fun _ ⟨t,ht,h⟩ => ⟨t,h⟩,fun x => by
        rw [finOneBallToInterval_open]
        change finOneBallToInterval x∈unitOpen ↔ liftedEdgePoint c s hc hs i (finOneBallToInterval x)∈openEdgeCell c s hc hs i
        constructor
        · intro h; exact ⟨_,h,rfl⟩
        · rintro ⟨t,ht,h⟩
          have he := liftedEdgePoint_injective c s hc hs i h
          exact he ▸ ht⟩
  · exact ⟨range (facePoint c s hc hs i),openFaceCell c s hc hs i,
      actualClosedDiskHomeo c s hc hs i,fun _ h => h.1,actualClosedDiskHomeo_open c s hc hs i⟩
  · exact Empty.elim i

theorem actualCell_open_pairwise (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    (univ : Set (Σ n,actualCell c s n)).PairwiseDisjoint
      (fun ni => (actualCellModel c s hc hs ni.1 ni.2).openCell) := by
  rintro ⟨n,i⟩ _ ⟨m,j⟩ _ hne
  rcases n with _|_|_|n <;> rcases m with _|_|_|m
  all_goals try {exact Empty.elim i}; try {exact Empty.elim j}
  · change Disjoint ({i.val}:Set (OnePoint (Scaled c s))) {j.val}
    apply Set.disjoint_left.mpr
    rintro z hz hz'
    apply hne
    have h : i=j := Subtype.ext (hz.symm.trans hz')
    subst j; rfl
  · change Disjoint ({i.val}:Set (OnePoint (Scaled c s))) (openEdgeCell c s hc hs j)
    apply Disjoint.symm
    exact (actual_open_edge_avoids_vertices c s hc hs j).mono_right (by rintro z rfl; exact i.property)
  · change Disjoint ({i.val}:Set (OnePoint (Scaled c s))) (openFaceCell c s hc hs j)
    exact (actual_faces_avoid_skeleton c s hc hs j).symm.mono_left (by rintro z rfl; exact Or.inl i.property)
  · change Disjoint (openEdgeCell c s hc hs i) ({j.val}:Set (OnePoint (Scaled c s)))
    exact (actual_open_edge_avoids_vertices c s hc hs i).mono_right (by rintro z rfl; exact j.property)
  · change Disjoint (openEdgeCell c s hc hs i) (openEdgeCell c s hc hs j)
    exact actual_open_edges_disjoint c s hc hs i j (fun h => hne (by subst j; rfl))
  · change Disjoint (openEdgeCell c s hc hs i) (openFaceCell c s hc hs j)
    exact (actual_faces_avoid_skeleton c s hc hs j).symm.mono_left (fun z hz => Or.inr (mem_iUnion.mpr ⟨i,hz⟩))
  · change Disjoint (openFaceCell c s hc hs i) ({j.val}:Set (OnePoint (Scaled c s)))
    exact (actual_faces_avoid_skeleton c s hc hs i).mono_right (by rintro z rfl; exact Or.inl j.property)
  · change Disjoint (openFaceCell c s hc hs i) (openEdgeCell c s hc hs j)
    exact (actual_faces_avoid_skeleton c s hc hs i).mono_right (fun z hz => Or.inr (mem_iUnion.mpr ⟨j,hz⟩))
  · change Disjoint (openFaceCell c s hc hs i) (openFaceCell c s hc hs j)
    exact actual_open_faces_disjoint c s hc hs i j (fun h => hne (by subst j; rfl))

theorem actualCell_boundary_lower (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (n : ℕ) (i : actualCell c s n) :
    (actualCellModel c s hc hs n i).closedCell \ (actualCellModel c s hc hs n i).openCell ⊆
      ⋃ (m : ℕ) (_ : m<n) (j : actualCell c s m), (actualCellModel c s hc hs m j).closedCell := by
  rcases n with _|_|_|n
  · exact fun _ h => False.elim (h.2 h.1)
  · intro z hz
    change z∈range (liftedEdgePoint c s hc hs i) \ openEdgeCell c s hc hs i at hz
    rw [← actual_open_edge_closure,edge_closure_exact] at hz
    have hv : z∈actualVertices c s := by
      rcases hz.1 with h|h
      · exact False.elim (hz.2 h)
      · rcases h with rfl|rfl
        · exact (liftedEdgePoint_endpoints_vertices c s hc hs i).1
        · exact (liftedEdgePoint_endpoints_vertices c s hc hs i).2
    exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨⟨z,hv⟩,rfl⟩⟩⟩
  · intro z hz
    change z∈range (facePoint c s hc hs i) \ openFaceCell c s hc hs i at hz
    rw [← actual_open_face_closure] at hz
    have hv := actual_face_attachment_in_skeleton c s hc hs i hz
    rw [actualSkeleton_closed_edges] at hv
    rcases hv with h|h
    · exact mem_iUnion.mpr ⟨0,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨⟨z,h⟩,rfl⟩⟩⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨1,mem_iUnion.mpr ⟨by decide,mem_iUnion.mpr ⟨e,he⟩⟩⟩
  · exact Empty.elim i

def actualCW (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    CWComplex (univ : Set (OnePoint (Scaled c s))) := by
  letI (n : ℕ) : Fintype (actualCell c s n) := actualCellFintype c s hs n
  let M := actualCellModel c s hc hs
  refine CWComplex.mk _ (actualCell c s) (fun n i => (M n i).characteristic)
    (fun _ _ => rfl) (fun n i => (M n i).characteristic_cont)
    (fun n i => (M n i).characteristic_inv_cont) ?_ ?_ ?_ ?_
  · simpa only [StandardCellModel.image_open] using actualCell_open_pairwise c s hc hs
  · intro n i
    refine ⟨fun m => Finset.univ,?_⟩
    intro x hx
    have hb := (M n i).sphere_image_boundary ⟨x,hx,rfl⟩
    have hl := actualCell_boundary_lower c s hc hs n i hb
    obtain ⟨m,hm⟩ := mem_iUnion.mp hl
    obtain ⟨hmn,hm⟩ := mem_iUnion.mp hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    exact mem_iUnion.mpr ⟨m,mem_iUnion.mpr ⟨hmn,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨Finset.mem_univ _,by
      rw [StandardCellModel.image_closed]; exact hj⟩⟩⟩⟩
  · intro A _ hA
    apply (actual_weak_topology c s hc hs A).mpr
    intro f
    have h := hA 2 f
    rw [StandardCellModel.image_closed] at h
    exact h
  · apply eq_univ_iff_forall.mpr
    intro z
    have hz : z∈⋃ f : FaceLabel, range (facePoint c s hc hs f) := by rw [actual_closed_faces_cover]; trivial
    obtain ⟨f,hf⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨2,mem_iUnion.mpr ⟨f,by rw [StandardCellModel.image_closed]; exact hf⟩⟩

#print axioms actualCell_open_pairwise
#print axioms actualCell_boundary_lower
#print axioms actualCW

theorem actualCW_cell_zero (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Nat.card (@Topology.RelCWComplex.cell (OnePoint (Scaled c s)) _ univ ∅ (actualCW c s hc hs) 0)=4 := by
  change Nat.card (actualVertices c s)=4
  exact actualVertices_four c s hs

theorem actualCW_cell_one (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Nat.card (@Topology.RelCWComplex.cell (OnePoint (Scaled c s)) _ univ ∅ (actualCW c s hc hs) 1)=12 := by
  change Nat.card EdgeLabel=12
  rw [Nat.card_eq_fintype_card,twelve_edge_labels]

theorem actualCW_cell_two (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Nat.card (@Topology.RelCWComplex.cell (OnePoint (Scaled c s)) _ univ ∅ (actualCW c s hc hs) 2)=8 := by
  change Nat.card FaceLabel=8
  rw [Nat.card_eq_fintype_card,eight_face_labels]

theorem actualCW_cell_higher_empty (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (n : ℕ) :
    IsEmpty (@Topology.RelCWComplex.cell (OnePoint (Scaled c s)) _ univ ∅ (actualCW c s hc hs) (n+3)) := by
  change IsEmpty Empty
  infer_instance

theorem actualCW_cell_finite (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (n : ℕ) :
    Finite (@Topology.RelCWComplex.cell (OnePoint (Scaled c s)) _ univ ∅ (actualCW c s hc hs) n) := by
  change Finite (actualCell c s n)
  letI := actualCellFintype c s hs n
  infer_instance

/-- Alternating finite cellular count of the literal Mathlib CWComplex instance.
    Euler homological invariance and classification are separate steps. -/
def actualCWAlternatingCount (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) : ℤ :=
  ∑ n ∈ Finset.range 3, (-1:ℤ)^n * (Nat.card (@Topology.RelCWComplex.cell (OnePoint (Scaled c s)) _ univ ∅ (actualCW c s hc hs) n) : ℤ)

theorem actualCWAlternatingCount_zero (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    actualCWAlternatingCount c s hc hs=0 := by
  unfold actualCWAlternatingCount
  simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,
    actualCW_cell_zero c s hc hs,actualCW_cell_one c s hc hs,actualCW_cell_two c s hc hs]
  norm_num

#print axioms actualCW_cell_zero
#print axioms actualCW_cell_one
#print axioms actualCW_cell_two
#print axioms actualCW_cell_higher_empty
#print axioms actualCW_cell_finite
#print axioms actualCWAlternatingCount_zero
end ThomasYauInner
