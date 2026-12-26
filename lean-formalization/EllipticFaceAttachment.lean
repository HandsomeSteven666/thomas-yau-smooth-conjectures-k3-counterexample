import EllipticStrictTriangle
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

/-- The straight barycentric homotopy from any point to the centroid. -/
def simplexContract (x : triangleSimplex) (t : unitInterval) : triangleSimplex :=
  ⟨((1-t.val)*x.val.1+t.val/3,(1-t.val)*x.val.2+t.val/3),by
    have h0 : 0≤1-t.val := sub_nonneg.mpr t.property.2
    have h1 := mul_nonneg h0 x.property.1
    have h2 := mul_nonneg h0 x.property.2.1
    have h3 := mul_nonneg h0 (sub_nonneg.mpr x.property.2.2)
    refine ⟨by linarith [t.property.1],by linarith [t.property.1],?_⟩
    change (1-t.val)*x.val.1+t.val/3 + ((1-t.val)*x.val.2+t.val/3)≤1
    nlinarith [t.property.1]⟩

theorem simplexContract_cont (x : triangleSimplex) : Continuous (simplexContract x) := by
  apply Continuous.subtype_mk
  exact (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
    (continuous_subtype_val.div_const 3)).prodMk
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add (continuous_subtype_val.div_const 3))

theorem simplexContract_zero (x : triangleSimplex) : simplexContract x edgeZero=x := by
  apply Subtype.ext
  simp [simplexContract,edgeZero]

theorem simplexContract_strict (x : triangleSimplex) (t : unitInterval) (ht : t∈unitOpen) :
    simplexContract x t∈strictTriangle := by
  have h0 : 0≤1-t.val := sub_nonneg.mpr t.property.2
  have h1 := mul_nonneg h0 x.property.1
  have h2 := mul_nonneg h0 x.property.2.1
  have h3 := mul_nonneg h0 (sub_nonneg.mpr x.property.2.2)
  change t.val∈Ioo (0:ℝ) 1 at ht
  refine ⟨by change 0<(1-t.val)*x.val.1+t.val/3; linarith [ht.1],
    by change 0<(1-t.val)*x.val.2+t.val/3; linarith [ht.1],?_⟩
  change (1-t.val)*x.val.1+t.val/3 + ((1-t.val)*x.val.2+t.val/3)<1
  nlinarith [ht.1]

theorem strictTriangle_dense : closure strictTriangle=univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  have hc := image_closure_subset_closure_image (s:=unitOpen) (simplexContract_cont x)
  rw [unitOpen_dense,image_univ] at hc
  have hx : x∈range (simplexContract x) := ⟨edgeZero,simplexContract_zero x⟩
  have hsub : simplexContract x '' unitOpen ⊆ strictTriangle := by rintro _ ⟨t,ht,rfl⟩; exact simplexContract_strict x t ht
  exact closure_mono hsub (hc hx)

/-- Geometric characteristic map remains a homeomorphism on its strict triangle. -/
def actualOpenFaceHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    strictTriangle ≃ₜ openFaceCell c s hc hs f := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  let H := ((facePoint_cont c s hc hs f).isClosedEmbedding (facePoint_injective c s hc hs f)).isEmbedding
  let g : strictTriangle → openFaceCell c s hc hs f := fun x => ⟨facePoint c s hc hs f x.val,actual_face_strict_inside c s hc hs f x.val x.property⟩
  have hg : Continuous g := ((facePoint_cont c s hc hs f).comp continuous_subtype_val).subtype_mk _
  have he : IsEmbedding g := by
    let q : openFaceCell c s hc hs f → OnePoint (Scaled c s) := Subtype.val
    exact IsEmbedding.of_comp (f:=g) (g:=q) hg continuous_subtype_val (H.comp IsEmbedding.subtypeVal)
  have hsur : Function.Surjective g := by
    rintro ⟨z,hz⟩
    rw [openFace_exact_strictImage] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨⟨x,hx⟩,rfl⟩
  exact he.toHomeomorphOfSurjective hsur

theorem actual_open_face_closure (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    closure (openFaceCell c s hc hs f)=range (facePoint c s hc hs f) := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  have hcont := facePoint_cont c s hc hs f
  apply subset_antisymm
  · exact closure_minimal (fun _ h => h.1) (isCompact_range hcont).isClosed
  · have h := image_closure_subset_closure_image (s:=strictTriangle) hcont
    rw [strictTriangle_dense,image_univ,← openFace_exact_strictImage] at h
    exact h

theorem actual_face_boundary_exact (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    closure (openFaceCell c s hc hs f) \ openFaceCell c s hc hs f =
      facePoint c s hc hs f '' (strictTriangleᶜ) := by
  rw [actual_open_face_closure]
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,h⟩
    exact ⟨x,fun hx => h (actual_face_strict_inside c s hc hs f x hx),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,rfl⟩,fun h => h.2 (actual_face_boundary_skeleton c s hc hs f x hx)⟩

theorem actual_face_attachment_in_skeleton (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    closure (openFaceCell c s hc hs f) \ openFaceCell c s hc hs f ⊆ actualSkeleton c s hc hs := by
  rw [actual_face_boundary_exact]
  rintro z ⟨x,hx,rfl⟩
  exact actual_face_boundary_skeleton c s hc hs f x hx

#print axioms strictTriangle_dense
#print axioms actualOpenFaceHomeo
#print axioms actual_open_face_closure
#print axioms actual_face_boundary_exact
#print axioms actual_face_attachment_in_skeleton
end ThomasYauInner
