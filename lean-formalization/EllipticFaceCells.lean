import EllipticCellSkeleton
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def openFaceCell (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    Set (OnePoint (Scaled c s)) := range (facePoint c s hc hs f) \ actualSkeleton c s hc hs

theorem remaining_outer_index (i j : Fin 3) (h : i≠j) : ∃ k : Fin 3, i≠k ∧ j≠k := by
  fin_cases i <;> fin_cases j <;> first | contradiction | exact ⟨0,by decide,by decide⟩ | exact ⟨1,by decide,by decide⟩ | exact ⟨2,by decide,by decide⟩

theorem distinct_face_collision_skeleton (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f g : FaceLabel) (hfg : f≠g) (x y : triangleSimplex)
    (h : facePoint c s hc hs f x=facePoint c s hc hs g y) :
    facePoint c s hc hs f x∈actualSkeleton c s hc hs := by
  obtain ⟨f,b⟩ := f
  obtain ⟨g,d⟩ := g
  cases f with
  | none =>
    cases g with
    | none =>
      have hbd : b≠d := fun h => hfg (by rw [h])
      have hh := inner_same_face_collision_branch c s _ _ b d hbd h
      exact Or.inl (Or.inl ⟨_,hh.2,rfl⟩)
    | some j =>
      obtain ⟨t,hx,hy⟩ := inner_outer_face_collision c s hc hs j b d _ _ h
      apply actualSkeleton_of_inner_projection c s hc hs j _ t
      change compactEllipticProjection c s (innerLift c s b (triangleHomeo c s hc.1 hs x))=_
      rw [hx,innerLift_projection]
      rfl
  | some i =>
    cases g with
    | none =>
      obtain ⟨t,hy,hx⟩ := inner_outer_face_collision c s hc hs i d b _ _ h.symm
      apply actualSkeleton_of_inner_projection c s hc hs i _ t
      change compactEllipticProjection c s (exteriorLift c s i b (actualOuterFaceHomeo c s hc.1 hs i x))=_
      rw [hx,exteriorLift_projection]
    | some j =>
      by_cases hij : i=j
      · subst j
        have hbd : b≠d := fun h => hfg (by rw [h])
        have hh := outer_same_face_collision_branch c s i _ _ b d hbd h
        apply Or.inl
        change compactEllipticProjection c s (exteriorLift c s i b (actualOuterFaceHomeo c s hc.1 hs i x)) ∈ compactBranchSet c s
        rw [exteriorLift_projection]
        exact hh.2
      · obtain ⟨k,hik,hjk⟩ := remaining_outer_index i j hij
        obtain ⟨t,hx,hy⟩ := outer_outer_face_collision c s hc hs i j k hij hik hjk b d _ _ h
        apply actualSkeleton_of_outer_projection c s hc hs k _ t
        change compactEllipticProjection c s (exteriorLift c s i b (actualOuterFaceHomeo c s hc.1 hs i x))=_
        rw [hx,exteriorLift_projection]

theorem actual_open_faces_disjoint (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f g : FaceLabel) (hfg : f≠g) : Disjoint (openFaceCell c s hc hs f) (openFaceCell c s hc hs g) := by
  rw [Set.disjoint_left]
  rintro p ⟨⟨x,rfl⟩,hx⟩ ⟨⟨y,hy⟩,_⟩
  exact hx (distinct_face_collision_skeleton c s hc hs f g hfg x y hy.symm)

theorem actual_open_faces_cover (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    (⋃ f : FaceLabel, openFaceCell c s hc hs f) = (actualSkeleton c s hc hs)ᶜ := by
  ext p
  constructor
  · intro h
    obtain ⟨f,hf⟩ := mem_iUnion.mp h
    exact hf.2
  · intro h
    obtain ⟨⟨f,x⟩,hx⟩ := eightFaceMap_surj c s hc hs p
    exact mem_iUnion.mpr ⟨f,⟨⟨x,hx⟩,h⟩⟩

theorem actualSkeleton_closed (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    IsClosed (actualSkeleton c s hc hs) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  rw [actualSkeleton_closed_edges]
  apply IsClosed.union
  · apply Set.Finite.isClosed
    apply finite_of_ncard_ne_zero
    rw [actualVertices_four c s hs]
    decide
  · exact isClosed_iUnion_of_finite (fun e => (isCompact_range (liftedEdgePoint_cont c s hc hs e)).isClosed)

theorem actual_open_face_open (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    IsOpen (openFaceCell c s hc hs f) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  let S := actualSkeleton c s hc hs ∪ ⋃ g : {g : FaceLabel // g≠f}, range (facePoint c s hc hs g.val)
  have hclosed : IsClosed S := (actualSkeleton_closed c s hc hs).union
    (isClosed_iUnion_of_finite (fun g => (isCompact_range (facePoint_cont c s hc hs g.val)).isClosed))
  have he : openFaceCell c s hc hs f=Sᶜ := by
    ext p
    constructor
    · rintro ⟨⟨x,rfl⟩,hx⟩ hp
      rcases hp with hp|hp
      · exact hx hp
      · obtain ⟨g,y,hy⟩ := mem_iUnion.mp hp
        exact hx (distinct_face_collision_skeleton c s hc hs f g.val (Ne.symm g.property) x y hy.symm)
    · intro hp
      have hn : p∉actualSkeleton c s hc hs := fun h => hp (Or.inl h)
      have hh : p∈⋃ g : FaceLabel,openFaceCell c s hc hs g := by
        rw [actual_open_faces_cover]; exact hn
      obtain ⟨g,hg⟩ := mem_iUnion.mp hh
      by_cases he : g=f
      · exact he ▸ hg
      · exact False.elim (hp (Or.inr (mem_iUnion.mpr ⟨⟨g,he⟩,hg.1⟩)))
  rw [he]
  exact hclosed.isOpen_compl

theorem eight_face_labels : Fintype.card FaceLabel=8 := by decide

#print axioms distinct_face_collision_skeleton
#print axioms actual_open_faces_disjoint
#print axioms actual_open_faces_cover
#print axioms actual_open_face_open
#print axioms eight_face_labels
end ThomasYauInner
