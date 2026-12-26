import EllipticFaceAttachment
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem liftedEdgePoint_injective (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    Function.Injective (liftedEdgePoint c s hc hs e) := by
  intro t u h
  have hp := congrArg (compactEllipticProjection c s) h
  rw [liftedEdgePoint_proj,liftedEdgePoint_proj] at hp
  obtain ⟨a,k,b⟩ := e
  cases a
  · exact innerEdgePoint_injective c s hc.1 hs k hp
  · exact outerEdgePoint_injective c s hc.1 hs k hp

def actualClosedEdgeHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    unitInterval ≃ₜ range (liftedEdgePoint c s hc hs e) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  exact ((liftedEdgePoint_cont c s hc hs e).isClosedEmbedding (liftedEdgePoint_injective c s hc hs e)).isEmbedding.toHomeomorph

def actualOpenEdgeHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    unitOpen ≃ₜ openEdgeCell c s hc hs e := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  let H := ((liftedEdgePoint_cont c s hc hs e).isClosedEmbedding (liftedEdgePoint_injective c s hc hs e)).isEmbedding
  let g : unitOpen → openEdgeCell c s hc hs e := fun x => ⟨liftedEdgePoint c s hc hs e x.val,⟨x.val,x.property,rfl⟩⟩
  have hg : Continuous g := ((liftedEdgePoint_cont c s hc hs e).comp continuous_subtype_val).subtype_mk _
  have he : IsEmbedding g := by
    let q : openEdgeCell c s hc hs e → OnePoint (Scaled c s) := Subtype.val
    exact IsEmbedding.of_comp (f:=g) (g:=q) hg continuous_subtype_val (H.comp IsEmbedding.subtypeVal)
  have hsur : Function.Surjective g := by
    rintro ⟨z,t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩
  exact he.toHomeomorphOfSurjective hsur

def actualClosedFaceHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    triangleSimplex ≃ₜ range (facePoint c s hc hs f) := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  exact ((facePoint_cont c s hc hs f).isClosedEmbedding (facePoint_injective c s hc hs f)).isEmbedding.toHomeomorph

theorem actual_edge_endpoints_distinct (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    liftedEdgePoint c s hc hs e edgeZero ≠ liftedEdgePoint c s hc hs e edgeOne := by
  intro h
  have he := liftedEdgePoint_injective c s hc hs e h
  have hh := congrArg Subtype.val he
  norm_num [edgeZero,edgeOne] at hh

theorem actual_closed_faces_cover (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    (⋃ f : FaceLabel, range (facePoint c s hc hs f))=univ := by
  apply eq_univ_iff_forall.mpr
  intro z
  obtain ⟨⟨f,x⟩,hx⟩ := eightFaceMap_surj c s hc hs z
  exact mem_iUnion.mpr ⟨f,x,hx⟩

theorem actual_cell_partition_cover (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    actualVertices c s ∪ (⋃ e : EdgeLabel, openEdgeCell c s hc hs e) ∪ (⋃ f : FaceLabel, openFaceCell c s hc hs f)=univ := by
  rw [actual_open_faces_cover]
  exact union_compl_self (actualSkeleton c s hc hs)

theorem actual_faces_avoid_skeleton (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    Disjoint (openFaceCell c s hc hs f) (actualSkeleton c s hc hs) := by
  exact Set.disjoint_left.mpr (fun _ h => h.2)

/-- Weak topology with respect to the actual finite closed face cover.
    In particular this gives the weak topology for the full vertex/edge/face
    characteristic maps, since the faces alone already cover. -/
theorem actual_weak_topology (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (A : Set (OnePoint (Scaled c s))) :
    IsClosed A ↔ ∀ f : FaceLabel, IsClosed (A ∩ range (facePoint c s hc hs f)) := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  constructor
  · intro h f
    exact h.inter ((isCompact_range (facePoint_cont c s hc hs f)).isClosed)
  · intro h
    have he : A=⋃ f : FaceLabel, A∩range (facePoint c s hc hs f) := by
      rw [← inter_iUnion,actual_closed_faces_cover c s hc hs,inter_univ]
    rw [he]
    exact isClosed_iUnion_of_finite h

/-- Euler sum of the actual characteristic-cell partition, using cardinalities
    of its actual cell sets (not counts of a proposed abstract complex). -/
def actualTriangularEulerSum (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) : ℤ :=
  (actualVertices c s).ncard - (range (openEdgeCell c s hc hs)).ncard +
    (range (openFaceCell c s hc hs)).ncard

theorem actualTriangularEulerSum_zero (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    actualTriangularEulerSum c s hc hs=0 := by
  unfold actualTriangularEulerSum
  rw [actualVertices_four c s hs,twelve_distinct_actual_open_edges c s hc hs,eight_distinct_actual_open_faces c s hc hs]
  norm_num

#print axioms actualClosedEdgeHomeo
#print axioms actualOpenEdgeHomeo
#print axioms actualClosedFaceHomeo
#print axioms actual_edge_endpoints_distinct
#print axioms actual_cell_partition_cover
#print axioms actual_weak_topology
#print axioms actualTriangularEulerSum_zero
end ThomasYauInner
