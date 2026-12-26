import EllipticCanonicalCorners
open scoped Topology
open Set Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def canonicalLeftInput (e : EdgeLabel) (t : unitInterval) : triangleSimplex :=
  if e.1 then raySimplexInput (outerEdgeLeft e.2.1) e.2.1 (rayEdgeParamInv t)
  else simplexEdgeInput e.2.1 t

def canonicalRightInput (e : EdgeLabel) (t : unitInterval) : triangleSimplex :=
  if e.1 then raySimplexInput (outerEdgeRight e.2.1) e.2.1 (rayEdgeParamInv t)
  else simplexEdgeInput 0 (diagonalBaseParam e.2.1 t)

theorem canonical_edge_left_point (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) (t : unitInterval) :
    facePoint c s hc hs (edgeLeftFace e) (canonicalLeftInput e t)=liftedEdgePoint c s hc hs e t := by
  apply face_matches_edge_projection c s hc hs _ _ e t (actual_edge_in_left_face c s hc hs e)
  rw [liftedEdgePoint_proj]
  obtain ⟨a,k,b⟩ := e
  cases a
  · rfl
  · let f := edgeLeftFace (true,k,b)
    let g := normalizedFaceSheet c s hc hs f
    have he := canonicalFaceLabel_recovers c s hc hs f
    change compactEllipticProjection c s (facePoint c s hc hs f (raySimplexInput (outerEdgeLeft k) k (rayEdgeParamInv t))) = outerEdgePoint c s hc.1 hs k t
    rw [← he]
    change compactEllipticProjection c s (canonicalFacePoint c s hc hs (some (outerEdgeLeft k)) g (raySimplexInput (outerEdgeLeft k) k (rayEdgeParamInv t)))=_
    rw [canonical_outer_ray_proj c s hc hs _ _ (outerEdgeLeft_ne k),rayEdgeParam_right_inv]

theorem canonical_edge_right_point (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) (t : unitInterval) :
    facePoint c s hc hs (edgeRightFace c s hc hs e) (canonicalRightInput e t)=liftedEdgePoint c s hc hs e t := by
  apply face_matches_edge_projection c s hc hs _ _ e t (actual_edge_in_right_face c s hc hs e)
  rw [liftedEdgePoint_proj]
  obtain ⟨a,k,b⟩ := e
  cases a
  · change compactEllipticProjection c s (facePoint c s hc hs (some k,innerSheetPair c s hc hs k b) (simplexEdgeInput 0 (diagonalBaseParam k t)))=baseEdgePoint c s hc hs (false,k,b) t
    rw [outer_projection_formula c s hc hs k _ _ (simplex_diagonal_ne_zero _),outer_diagonal_affine,diagonalBaseParam_invol]
    rfl
  · let f := edgeRightFace c s hc hs (true,k,b)
    let g := normalizedFaceSheet c s hc hs f
    have he := canonicalFaceLabel_recovers c s hc hs f
    change compactEllipticProjection c s (facePoint c s hc hs f (raySimplexInput (outerEdgeRight k) k (rayEdgeParamInv t))) = outerEdgePoint c s hc.1 hs k t
    rw [← he]
    change compactEllipticProjection c s (canonicalFacePoint c s hc hs (some (outerEdgeRight k)) g (raySimplexInput (outerEdgeRight k) k (rayEdgeParamInv t)))=_
    rw [canonical_outer_ray_proj c s hc hs _ _ (outerEdgeRight_ne k),rayEdgeParam_right_inv]

/-- A map respecting the canonical seams and common vertex labels descends
through the actual geometric quotient. The data are independent of c,s. -/
structure CanonicalCompatible {Y : Type*} (F : FaceLabel→triangleSimplex→Y) : Prop where
  vertex : ∀ a a' b b' j j', canonicalCornerLabel a j=canonicalCornerLabel a' j' →
    F (a,b) (simplexCorner j)=F (a',b') (simplexCorner j')
  inner : ∀ i b t, F (some i,b) (simplexEdgeInput 0 t)=F (none,b) (simplexEdgeInput i (diagonalBaseParam i t))
  outer : ∀ k b t, F (some (outerEdgeLeft k),b) (raySimplexInput (outerEdgeLeft k) k t)=
    F (some (outerEdgeRight k),!b) (raySimplexInput (outerEdgeRight k) k t)

def canonicalFaceValue {Y : Type*} (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (F : FaceLabel→triangleSimplex→Y) (f : FaceLabel) (x : triangleSimplex) : Y :=
  F (f.1,normalizedFaceSheet c s hc hs f) x

theorem compatible_edge_values {Y : Type*} (F : FaceLabel→triangleSimplex→Y) (hF : CanonicalCompatible F)
    (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) (t : unitInterval) :
    canonicalFaceValue c s hc hs F (edgeLeftFace e) (canonicalLeftInput e t) =
      canonicalFaceValue c s hc hs F (edgeRightFace c s hc hs e) (canonicalRightInput e t) := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · have he := normalized_inner_equal c s hc hs k b
    change F (none,b) (simplexEdgeInput k t)=
      F (some k,normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs (false,k,b))) (simplexEdgeInput 0 (diagonalBaseParam k t))
    change b=normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs (false,k,b)) at he
    rw [← he]
    have hh := hF.inner k b (diagonalBaseParam k t)
    rw [diagonalBaseParam_invol] at hh
    exact hh.symm
  · let d := normalizedFaceSheet c s hc hs (edgeLeftFace (true,k,b))
    have he := normalized_outer_opposite c s hc hs k b
    change F (some (outerEdgeLeft k),d) (raySimplexInput (outerEdgeLeft k) k (rayEdgeParamInv t))=
      F (some (outerEdgeRight k),normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs (true,k,b)))
        (raySimplexInput (outerEdgeRight k) k (rayEdgeParamInv t))
    rw [he]
    exact hF.outer k d (rayEdgeParamInv t)

theorem compatible_actual_collision {Y : Type*} (F : FaceLabel→triangleSimplex→Y) (hF : CanonicalCompatible F)
    (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f g : FaceLabel) (x y : triangleSimplex)
    (h : facePoint c s hc hs f x=facePoint c s hc hs g y) :
    canonicalFaceValue c s hc hs F f x=canonicalFaceValue c s hc hs F g y := by
  by_cases hfg : f=g
  · subst g
    rw [facePoint_injective c s hc hs f h]
  let z := facePoint c s hc hs f x
  by_cases hz : z∈actualVertices c s
  · obtain ⟨v,hv⟩ := (actualVertexPoint_range c s hc.1 hs).symm ▸ hz
    have hf : canonicalFacePoint c s hc hs f.1 (normalizedFaceSheet c s hc hs f) x=actualVertexPoint c s v := by
      unfold canonicalFacePoint; rw [canonicalFaceLabel_recovers]; exact hv.symm
    have hg : canonicalFacePoint c s hc hs g.1 (normalizedFaceSheet c s hc hs g) y=actualVertexPoint c s v := by
      unfold canonicalFacePoint; rw [canonicalFaceLabel_recovers,← h]; exact hv.symm
    obtain ⟨j,hx,hj⟩ := canonical_vertex_preimage c s hc hs _ _ _ _ hf
    obtain ⟨j',hy,hj'⟩ := canonical_vertex_preimage c s hc hs _ _ _ _ hg
    rw [hx,hy]
    exact hF.vertex _ _ _ _ _ _ (hj.trans hj'.symm)
  · obtain ⟨e,⟨t,ht,he⟩,hf,hg⟩ :=
      regular_face_intersection_incident_edge c s hc hs f g hfg z ⟨x,rfl⟩ ⟨y,h.symm⟩ hz
    rcases hf with hf|hf <;> rcases hg with hg|hg
    · exact False.elim (hfg (hf.trans hg.symm))
    · subst f; subst g
      have hx : x=canonicalLeftInput e t :=
        facePoint_injective c s hc hs _ (he.symm.trans (canonical_edge_left_point c s hc hs e t).symm)
      have hy : y=canonicalRightInput e t :=
        facePoint_injective c s hc hs _ (h.symm.trans (he.symm.trans (canonical_edge_right_point c s hc hs e t).symm))
      rw [hx,hy]
      exact compatible_edge_values F hF c s hc hs e t
    · subst f; subst g
      have hx : x=canonicalRightInput e t :=
        facePoint_injective c s hc hs _ (he.symm.trans (canonical_edge_right_point c s hc hs e t).symm)
      have hy : y=canonicalLeftInput e t :=
        facePoint_injective c s hc hs _ (h.symm.trans (he.symm.trans (canonical_edge_left_point c s hc hs e t).symm))
      rw [hx,hy]
      exact (compatible_edge_values F hF c s hc hs e t).symm
    · exact False.elim (hfg (hf.trans hg.symm))

theorem canonical_actual_compatible (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    CanonicalCompatible (fun f : FaceLabel => canonicalFacePoint c s hc hs f.1 f.2) :=
  ⟨fun _ _ _ _ _ _ h => by rw [canonical_corner_vertex,canonical_corner_vertex,h],
    canonical_inner_outer_seam c s hc hs, canonical_outer_outer_seam c s hc hs⟩

def canonicalEightFaceMap (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    EightTriangles → OnePoint (Scaled c s) := fun x => canonicalFacePoint c s hc hs x.1.1 x.1.2 x.2

theorem canonicalEightFaceMap_cont (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Continuous (canonicalEightFaceMap c s hc hs) :=
  continuous_sigma (fun f => facePoint_cont c s hc hs (canonicalFaceLabel c s hc hs f.1 f.2))

theorem canonicalEightFaceMap_surj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Function.Surjective (canonicalEightFaceMap c s hc hs) := by
  intro z
  obtain ⟨⟨f,x⟩,hx⟩ := eightFaceMap_surj c s hc hs z
  refine ⟨⟨(f.1,normalizedFaceSheet c s hc hs f),x⟩,?_⟩
  change facePoint c s hc hs (canonicalFaceLabel c s hc hs f.1 (normalizedFaceSheet c s hc hs f)) x=z
  rw [canonicalFaceLabel_recovers]
  exact hx

theorem canonical_collision_parameter_independent (c s c' s' : ℝ)
    (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (hc' : c'∈Ioo (0:ℝ) 1) (hs' : s'≠0)
    (x y : EightTriangles) :
    canonicalEightFaceMap c s hc hs x=canonicalEightFaceMap c s hc hs y ↔
      canonicalEightFaceMap c' s' hc' hs' x=canonicalEightFaceMap c' s' hc' hs' y := by
  obtain ⟨⟨a,b⟩,x⟩ := x
  obtain ⟨⟨a',b'⟩,y⟩ := y
  constructor <;> intro h
  · have he := compatible_actual_collision _ (canonical_actual_compatible c' s' hc' hs')
      c s hc hs (canonicalFaceLabel c s hc hs a b) (canonicalFaceLabel c s hc hs a' b') x y h
    simpa only [canonicalFaceValue,canonicalFaceLabel_gauge,canonicalEightFaceMap] using he
  · have he := compatible_actual_collision _ (canonical_actual_compatible c s hc hs)
      c' s' hc' hs' (canonicalFaceLabel c' s' hc' hs' a b) (canonicalFaceLabel c' s' hc' hs' a' b') x y h
    simpa only [canonicalFaceValue,canonicalFaceLabel_gauge,canonicalEightFaceMap] using he

#print axioms compatible_actual_collision
#print axioms canonical_collision_parameter_independent

def referenceFaceSetoid : Setoid EightTriangles :=
  Setoid.ker (canonicalEightFaceMap (1/2) 1 (by norm_num) one_ne_zero)

abbrev ReferenceSurface := Quotient referenceFaceSetoid

def referenceToActual (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    ReferenceSurface → OnePoint (Scaled c s) :=
  Quotient.lift (canonicalEightFaceMap c s hc hs) (fun x y h =>
    (canonical_collision_parameter_independent (1/2) 1 c s (by norm_num) one_ne_zero hc hs x y).mp h)

theorem referenceToActual_cont (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Continuous (referenceToActual c s hc hs) :=
  (canonicalEightFaceMap_cont c s hc hs).quotient_lift _

theorem referenceToActual_bij (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Function.Bijective (referenceToActual c s hc hs) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ x =>
    induction b using Quotient.inductionOn with | _ y =>
    intro h
    exact Quotient.sound ((canonical_collision_parameter_independent c s (1/2) 1 hc hs (by norm_num) one_ne_zero x y).mp h)
  · intro p
    obtain ⟨x,hx⟩ := canonicalEightFaceMap_surj c s hc hs p
    exact ⟨Quotient.mk _ x,hx⟩

def referenceSurfaceHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    ReferenceSurface ≃ₜ OnePoint (Scaled c s) := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  exact ((referenceToActual_cont c s hc hs).isClosedEmbedding (referenceToActual_bij c s hc hs).1).isEmbedding.toHomeomorphOfSurjective
    (referenceToActual_bij c s hc hs).2

def actualSurfacesHomeo (c s c' s' : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (hc' : c'∈Ioo (0:ℝ) 1) (hs' : s'≠0) :
    OnePoint (Scaled c s) ≃ₜ OnePoint (Scaled c' s') :=
  (referenceSurfaceHomeo c s hc hs).symm.trans (referenceSurfaceHomeo c' s' hc' hs')

#print axioms referenceSurfaceHomeo
#print axioms actualSurfacesHomeo
end ThomasYauInner
