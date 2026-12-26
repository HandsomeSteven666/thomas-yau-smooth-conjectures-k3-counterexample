import EllipticSheetNormalization
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def canonicalFaceLabel (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (a : Option (Fin 3)) (b : Bool) : FaceLabel :=
  (a,match a with | none => b | some i => innerSheetPair c s hc hs i b)

def canonicalFacePoint (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : Option (Fin 3)) (b : Bool) (x : triangleSimplex) : OnePoint (Scaled c s) :=
  facePoint c s hc hs (canonicalFaceLabel c s hc hs a b) x

theorem canonicalFaceLabel_gauge (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (a : Option (Fin 3)) (b : Bool) :
    normalizedFaceSheet c s hc hs (canonicalFaceLabel c s hc hs a b)=b := by
  cases a
  · rfl
  · simp [normalizedFaceSheet,canonicalFaceLabel]

theorem canonicalFaceLabel_recovers (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    canonicalFaceLabel c s hc hs f.1 (normalizedFaceSheet c s hc hs f)=f := by
  obtain ⟨a,b⟩ := f
  cases a
  · rfl
  · simp [normalizedFaceSheet,canonicalFaceLabel]

def flippedInterval (t : unitInterval) : unitInterval := ⟨1-t.val,by linarith [t.property.1,t.property.2],by linarith [t.property.1,t.property.2]⟩

def simplexEdgeInput (i : Fin 3) (t : unitInterval) : triangleSimplex :=
  ⟨innerEdgeParam i t,(innerEdgeParam_mem i t).1⟩

def diagonalBaseParam (i : Fin 3) (t : unitInterval) : unitInterval :=
  if i=0 then t else flippedInterval t

theorem simplex_diagonal_radius (t : unitInterval) : triangleRadius (simplexEdgeInput 0 t).val=1 := by
  simp [simplexEdgeInput,innerEdgeParam,triangleRadius]

theorem simplex_diagonal_ne_zero (t : unitInterval) : (simplexEdgeInput 0 t).val≠0 := by
  intro h
  have hh := simplex_diagonal_radius t
  rw [h] at hh
  norm_num [triangleRadius] at hh

theorem outer_diagonal_affine (i : Fin 3) (t : unitInterval) :
    outerAffine i (radialInversion (simplexEdgeInput 0 t).val)=innerEdgeParam i (diagonalBaseParam i t) := by
  simp only [radialInversion,simplex_diagonal_radius,pow_one,one_pow,div_one]
  fin_cases i <;> apply Prod.ext <;>
    norm_num [outerAffine,innerEdgeParam,simplexEdgeInput,diagonalBaseParam,flippedInterval,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> ring

theorem face_matches_edge_projection (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (x : triangleSimplex) (e : EdgeLabel) (t : unitInterval)
    (ha : range (liftedEdgePoint c s hc hs e) ⊆ range (facePoint c s hc hs f))
    (h : compactEllipticProjection c s (facePoint c s hc hs f x)=
      compactEllipticProjection c s (liftedEdgePoint c s hc hs e t)) :
    facePoint c s hc hs f x=liftedEdgePoint c s hc hs e t := by
  obtain ⟨y,hy⟩ := ha ⟨t,rfl⟩
  rw [← hy] at h
  exact hy ▸ congrArg (facePoint c s hc hs f) (facePoint_projection_injective c s hc hs f h)

theorem canonical_inner_outer_seam (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i : Fin 3) (b : Bool) (t : unitInterval) :
    canonicalFacePoint c s hc hs (some i) b (simplexEdgeInput 0 t) =
      canonicalFacePoint c s hc hs none b (simplexEdgeInput i (diagonalBaseParam i t)) := by
  let e : EdgeLabel := (false,i,b)
  let u := diagonalBaseParam i t
  have hL : canonicalFaceLabel c s hc hs none b=edgeLeftFace e := rfl
  have hR : canonicalFaceLabel c s hc hs (some i) b=edgeRightFace c s hc hs e := rfl
  have hps : compactEllipticProjection c s (canonicalFacePoint c s hc hs (some i) b (simplexEdgeInput 0 t))=
      compactEllipticProjection c s (liftedEdgePoint c s hc hs e u) := by
    change compactEllipticProjection c s (facePoint c s hc hs (some i,innerSheetPair c s hc hs i b) (simplexEdgeInput 0 t))=_
    rw [outer_projection_formula c s hc hs i _ _ (simplex_diagonal_ne_zero t),outer_diagonal_affine,liftedEdgePoint_proj]
    rfl
  have hpi : compactEllipticProjection c s (canonicalFacePoint c s hc hs none b (simplexEdgeInput i u))=
      compactEllipticProjection c s (liftedEdgePoint c s hc hs e u) := by
    rw [liftedEdgePoint_proj]; rfl
  unfold canonicalFacePoint
  rw [face_matches_edge_projection c s hc hs _ _ e u (hR.symm ▸ actual_edge_in_right_face c s hc hs e) hps,
    face_matches_edge_projection c s hc hs _ _ e u (hL.symm ▸ actual_edge_in_left_face c s hc hs e) hpi]

#print axioms canonical_inner_outer_seam

def raySimplexInput (i k : Fin 3) (t : unitInterval) : triangleSimplex :=
  ⟨if k=outerEdgeLeft i then (t.val,0) else (0,t.val),by
    split <;> exact ⟨by first | exact t.property.1 | exact le_rfl,
      by first | exact t.property.1 | exact le_rfl,by simpa using t.property.2⟩⟩

def rayEdgeParam (t : unitInterval) : unitInterval :=
  ⟨3*t.val/(1+2*t.val),by
    have hp : 0<1+2*t.val := by linarith [t.property.1]
    exact ⟨div_nonneg (by linarith [t.property.1]) hp.le,(div_le_iff₀ hp).mpr (by linarith [t.property.2])⟩⟩

theorem rayEdgeParam_zero (t : unitInterval) (ht : t.val=0) : (rayEdgeParam t).val=0 := by
  simp [rayEdgeParam,ht]

theorem rayEdgeParam_ne_zero (t : unitInterval) (ht : t.val≠0) : (rayEdgeParam t).val≠0 := by
  have hp : 0<1+2*t.val := by linarith [t.property.1]
  exact div_ne_zero (mul_ne_zero (by norm_num) ht) hp.ne'

theorem rayEdgeParam_inversion (t : unitInterval) (ht : t.val≠0) :
    (rayEdgeParam t).val⁻¹-1=(t.val⁻¹-1)/3 := by
  have hp : 0<1+2*t.val := by linarith [t.property.1]
  change (3*t.val/(1+2*t.val))⁻¹-1=_
  field_simp [ht,hp.ne']; ring

theorem raySimplex_radial (i k : Fin 3) (t : unitInterval) (ht : t.val≠0) :
    radialInversion (raySimplexInput i k t).val =
      if k=outerEdgeLeft i then (t.val⁻¹,0) else (0,t.val⁻¹) := by
  by_cases h : k=outerEdgeLeft i <;> simp [raySimplexInput,radialInversion,triangleRadius,h] <;>
    field_simp [ht] <;> ring

theorem outer_ray_affine (i k : Fin 3) (hik : i≠k) (u : ℝ) :
    outerAffine i (if k=outerEdgeLeft i then (u,0) else (0,u)) = outerRay k ((u-1)/3) := by
  fin_cases i <;> fin_cases k <;> first | contradiction |
    (apply Prod.ext <;> norm_num [outerAffine,outerRay,outerEdgeLeft,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> ring)

theorem canonical_outer_ray_proj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i k : Fin 3)
    (hik : i≠k) (b : Bool) (t : unitInterval) :
    compactEllipticProjection c s (canonicalFacePoint c s hc hs (some i) b (raySimplexInput i k t)) =
      outerEdgePoint c s hc.1 hs k (rayEdgeParam t) := by
  by_cases h0 : t.val=0
  · have hx : (raySimplexInput i k t).val=0 := by simp [raySimplexInput,h0]
    change compactEllipticProjection c s (exteriorLift c s i (innerSheetPair c s hc hs i b)
      (actualOuterFaceHomeo c s hc.1 hs i (raySimplexInput i k t)))=_
    rw [exteriorLift_projection]
    change (actualBaryHomeo c s hc.1 hs).onePointCongr
      ((outerAffineHomeo i).onePointCongr (exteriorTriangleParam (raySimplexInput i k t)))=_
    rw [exteriorTriangleParam,if_pos hx]
    simp [outerEdgePoint,outerEdgeParam,rayEdgeParam_zero t h0]
  · have hx : (raySimplexInput i k t).val≠0 := by
      intro h
      by_cases he : k=outerEdgeLeft i
      · have hh := congrArg Prod.fst h
        exact h0 (by simpa [raySimplexInput,he] using hh)
      · have hh := congrArg Prod.snd h
        exact h0 (by simpa [raySimplexInput,he] using hh)
    change compactEllipticProjection c s (facePoint c s hc hs (some i,innerSheetPair c s hc hs i b) (raySimplexInput i k t))=_
    rw [outer_projection_formula c s hc hs i _ _ hx,raySimplex_radial i k t h0,outer_ray_affine i k hik]
    unfold outerEdgePoint outerEdgeParam
    rw [if_neg (rayEdgeParam_ne_zero t h0),rayEdgeParam_inversion t h0]
    rfl

theorem canonical_outer_outer_seam (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (k : Fin 3) (b : Bool) (t : unitInterval) :
    canonicalFacePoint c s hc hs (some (outerEdgeLeft k)) b (raySimplexInput (outerEdgeLeft k) k t) =
      canonicalFacePoint c s hc hs (some (outerEdgeRight k)) (!b) (raySimplexInput (outerEdgeRight k) k t) := by
  let e : EdgeLabel := (true,k,innerSheetPair c s hc hs (outerEdgeLeft k) b)
  let u := rayEdgeParam t
  have hL : canonicalFaceLabel c s hc hs (some (outerEdgeLeft k)) b=edgeLeftFace e := rfl
  have hR : canonicalFaceLabel c s hc hs (some (outerEdgeRight k)) (!b)=edgeRightFace c s hc hs e := by
    have hh := normalized_seam_table c s hc hs e
    rw [← hL,canonicalFaceLabel_gauge] at hh
    change normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs e)= !b at hh
    rw [← hh]
    exact canonicalFaceLabel_recovers c s hc hs (edgeRightFace c s hc hs e)
  have hpL : compactEllipticProjection c s (canonicalFacePoint c s hc hs (some (outerEdgeLeft k)) b (raySimplexInput (outerEdgeLeft k) k t))=
      compactEllipticProjection c s (liftedEdgePoint c s hc hs e u) := by
    rw [canonical_outer_ray_proj c s hc hs _ _ (outerEdgeLeft_ne k),liftedEdgePoint_proj]
    rfl
  have hpR : compactEllipticProjection c s (canonicalFacePoint c s hc hs (some (outerEdgeRight k)) (!b) (raySimplexInput (outerEdgeRight k) k t))=
      compactEllipticProjection c s (liftedEdgePoint c s hc hs e u) := by
    rw [canonical_outer_ray_proj c s hc hs _ _ (outerEdgeRight_ne k),liftedEdgePoint_proj]
    rfl
  unfold canonicalFacePoint
  rw [face_matches_edge_projection c s hc hs _ _ e u (hL.symm ▸ actual_edge_in_left_face c s hc hs e) hpL,
    face_matches_edge_projection c s hc hs _ _ e u (hR.symm ▸ actual_edge_in_right_face c s hc hs e) hpR]

#print axioms canonical_outer_outer_seam
end ThomasYauInner
