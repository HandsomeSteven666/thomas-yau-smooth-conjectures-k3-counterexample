import EllipticCanonicalSeams
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def simplexCorner (j : Fin 3) : triangleSimplex := ⟨if j=0 then (0,0) else if j=1 then (1,0) else (0,1),by
  fin_cases j <;> norm_num [triangleSimplex,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]⟩

def canonicalCornerLabel (a : Option (Fin 3)) (j : Fin 3) : Fin 4 :=
  match a with
  | none => j.succ
  | some i => if j=0 then 0 else if j=1 then (outerEdgeLeft i).succ else (outerEdgeRight i).succ

theorem outer_corner_zero (i : Fin 3) : raySimplexInput i (outerEdgeLeft i) edgeZero=simplexCorner 0 := by
  apply Subtype.ext
  simp [raySimplexInput,edgeZero,simplexCorner]

theorem outer_corner_one (i : Fin 3) : raySimplexInput i (outerEdgeLeft i) edgeOne=simplexCorner 1 := by
  apply Subtype.ext
  simp [raySimplexInput,edgeOne,simplexCorner]

theorem outer_corner_two (i : Fin 3) : raySimplexInput i (outerEdgeRight i) edgeOne=simplexCorner 2 := by
  apply Subtype.ext
  simp [raySimplexInput,edgeOne,simplexCorner,Ne.symm (outerEdgeLeft_ne_right i),show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem rayEdgeParam_edgeZero : rayEdgeParam edgeZero=edgeZero := by
  apply Subtype.ext; simp [rayEdgeParam,edgeZero]

theorem rayEdgeParam_edgeOne : rayEdgeParam edgeOne=edgeOne := by
  apply Subtype.ext; norm_num [rayEdgeParam,edgeOne]

theorem canonical_corner_projection (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : Option (Fin 3)) (b : Bool) (j : Fin 3) :
    compactEllipticProjection c s (canonicalFacePoint c s hc hs a b (simplexCorner j)) =
      baseVertexPoint c s (canonicalCornerLabel a j) := by
  cases a with
  | none =>
    change (triangleParam c s (simplexCorner j).val : OnePoint ℂ)=baseVertexPoint c s j.succ
    simp only [baseVertexPoint,Fin.succ_ne_zero,dif_neg,Fin.pred_succ]
    apply congrArg (fun z : ℂ => (z : OnePoint ℂ))
    apply Complex.ext <;> fin_cases j <;>
      norm_num [triangleParam,simplexCorner,branchVertex,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,
        pow_two,Complex.mul_re,Complex.mul_im]
  | some i =>
    fin_cases j
    · change compactEllipticProjection c s (canonicalFacePoint c s hc hs (some i) b (simplexCorner 0))=baseVertexPoint c s (canonicalCornerLabel (some i) 0)
      rw [← outer_corner_zero i,canonical_outer_ray_proj c s hc hs i _ (Ne.symm (outerEdgeLeft_ne i)),rayEdgeParam_edgeZero,outerEdgePoint_first]
      rfl
    · change compactEllipticProjection c s (canonicalFacePoint c s hc hs (some i) b (simplexCorner 1))=baseVertexPoint c s (canonicalCornerLabel (some i) 1)
      rw [← outer_corner_one i,canonical_outer_ray_proj c s hc hs i _ (Ne.symm (outerEdgeLeft_ne i)),rayEdgeParam_edgeOne,outerEdgePoint_last]
      change _=baseVertexPoint c s (outerEdgeLeft i).succ
      simp [baseVertexPoint]
    · change compactEllipticProjection c s (canonicalFacePoint c s hc hs (some i) b (simplexCorner 2))=baseVertexPoint c s (canonicalCornerLabel (some i) 2)
      rw [← outer_corner_two i,canonical_outer_ray_proj c s hc hs i _ (Ne.symm (outerEdgeRight_ne i)),rayEdgeParam_edgeOne,outerEdgePoint_last]
      change _=baseVertexPoint c s (outerEdgeRight i).succ
      simp [baseVertexPoint]

theorem canonical_corner_vertex (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : Option (Fin 3)) (b : Bool) (j : Fin 3) :
    canonicalFacePoint c s hc hs a b (simplexCorner j)=actualVertexPoint c s (canonicalCornerLabel a j) := by
  apply branch_lifts_unique c s
  · rw [canonical_corner_projection,actualVertexPoint_proj]
  · rw [canonical_corner_projection]; exact baseVertexPoint_mem c s _

theorem canonical_corner_labels_cover (a : Option (Fin 3)) (v : Fin 4) :
    v≠faceBaseLabel (a,false) → ∃ j : Fin 3, canonicalCornerLabel a j=v := by
  cases a with
  | none => fin_cases v <;> decide
  | some i => fin_cases i <;> fin_cases v <;> decide

theorem canonical_vertex_preimage (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : Option (Fin 3)) (b : Bool) (x : triangleSimplex) (v : Fin 4)
    (h : canonicalFacePoint c s hc hs a b x=actualVertexPoint c s v) :
    ∃ j : Fin 3, x=simplexCorner j ∧ canonicalCornerLabel a j=v := by
  have hmem : actualVertexPoint c s v∈range (facePoint c s hc hs (canonicalFaceLabel c s hc hs a b)) := ⟨x,h⟩
  have hv := (vertex_in_face_iff c s hc hs _ v).mp hmem
  obtain ⟨j,hj⟩ := canonical_corner_labels_cover a v hv
  have he : canonicalFacePoint c s hc hs a b x=canonicalFacePoint c s hc hs a b (simplexCorner j) := by
    rw [canonical_corner_vertex,hj,h]
  exact ⟨j,facePoint_injective c s hc hs _ he,hj⟩

theorem diagonalBaseParam_invol (i : Fin 3) (t : unitInterval) :
    diagonalBaseParam i (diagonalBaseParam i t)=t := by
  by_cases hi : i=0
  · simp [diagonalBaseParam,hi]
  · apply Subtype.ext; simp [diagonalBaseParam,hi,flippedInterval]

def rayEdgeParamInv (u : unitInterval) : unitInterval :=
  ⟨u.val/(3-2*u.val),by
    have hd : 0<3-2*u.val := by linarith [u.property.2]
    exact ⟨div_nonneg u.property.1 hd.le,(div_le_iff₀ hd).mpr (by linarith [u.property.2])⟩⟩

theorem rayEdgeParam_right_inv (u : unitInterval) : rayEdgeParam (rayEdgeParamInv u)=u := by
  apply Subtype.ext
  have hd : 0<3-2*u.val := by linarith [u.property.2]
  change 3*(u.val/(3-2*u.val))/(1+2*(u.val/(3-2*u.val)))=u.val
  have hh : 0<1+2*(u.val/(3-2*u.val)) := by linarith [div_nonneg u.property.1 hd.le]
  field_simp [hd.ne',hh.ne']

#print axioms canonical_corner_vertex
#print axioms canonical_vertex_preimage
#print axioms rayEdgeParam_right_inv
end ThomasYauInner
