import EllipticActualCW
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def baseVertexPoint (c s : ℝ) (v : Fin 4) : OnePoint ℂ :=
  if hv : v=0 then OnePoint.infty else (branchVertex c s (v.pred hv) : OnePoint ℂ)

def edgeFirstLabel (e : EdgeLabel) : Fin 4 :=
  if e.1 then 0 else (innerEdgeFirst e.2.1).succ

def edgeLastLabel (e : EdgeLabel) : Fin 4 :=
  if e.1 then e.2.1.succ else (innerEdgeLast e.2.1).succ

def faceBaseLabel (f : FaceLabel) : Fin 4 :=
  match f.1 with | none => 0 | some i => i.succ

theorem liftedEdge_first_proj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    compactEllipticProjection c s (liftedEdgePoint c s hc hs e edgeZero)=baseVertexPoint c s (edgeFirstLabel e) := by
  rw [liftedEdgePoint_proj]
  obtain ⟨a,k,b⟩ := e
  cases a
  · change innerEdgePoint c s k edgeZero=baseVertexPoint c s (innerEdgeFirst k).succ
    rw [innerEdgePoint_first]
    simp [baseVertexPoint]
  · change outerEdgePoint c s hc.1 hs k edgeZero=baseVertexPoint c s 0
    rw [outerEdgePoint_first]; simp [baseVertexPoint]

theorem liftedEdge_last_proj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    compactEllipticProjection c s (liftedEdgePoint c s hc hs e edgeOne)=baseVertexPoint c s (edgeLastLabel e) := by
  rw [liftedEdgePoint_proj]
  obtain ⟨a,k,b⟩ := e
  cases a
  · change innerEdgePoint c s k edgeOne=baseVertexPoint c s (innerEdgeLast k).succ
    rw [innerEdgePoint_last]; simp [baseVertexPoint]
  · change outerEdgePoint c s hc.1 hs k edgeOne=baseVertexPoint c s k.succ
    rw [outerEdgePoint_last]; simp [baseVertexPoint]

def innerSheetPair (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i : Fin 3) : Bool ≃ Bool :=
  Classical.choose (inner_edge_lift_equiv c s hc hs i)

def outerSheetPair (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) : Bool ≃ Bool :=
  Classical.choose (outer_edge_lift_equiv c s hc hs (outerEdgeLeft k) (outerEdgeRight k) k
    (outerEdgeLeft_ne_right k) (outerEdgeLeft_ne k) (outerEdgeRight_ne k))

def edgeLeftFace (e : EdgeLabel) : FaceLabel :=
  if e.1 then (some (outerEdgeLeft e.2.1), e.2.2) else (none,e.2.2)

def edgeRightFace (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) : FaceLabel :=
  if e.1 then (some (outerEdgeRight e.2.1), outerSheetPair c s hc hs e.2.1 e.2.2)
  else (some e.2.1,innerSheetPair c s hc hs e.2.1 e.2.2)

theorem actual_edge_in_left_face (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    range (liftedEdgePoint c s hc hs e) ⊆ range (facePoint c s hc hs (edgeLeftFace e)) := by
  rintro z ⟨t,rfl⟩
  obtain ⟨a,k,b⟩ := e
  cases a
  · let H := triangleHomeo c s hc.1 hs
    exact ⟨H.symm (innerEdgeInput c s hc.1 hs k t),by simp [facePoint,edgeLeftFace,liftedEdgePoint,H]⟩
  · let H := actualOuterFaceHomeo c s hc.1 hs (outerEdgeLeft k)
    let x : actualOuterCompact c s (outerEdgeLeft k) :=
      ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs _ _ _
        (outerEdgeLeft_ne_right _) (outerEdgeLeft_ne _) (outerEdgeRight_ne _) t).1⟩
    exact ⟨H.symm x,by simp [facePoint,edgeLeftFace,liftedEdgePoint,H,x]⟩

theorem actual_edge_in_right_face (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    range (liftedEdgePoint c s hc hs e) ⊆ range (facePoint c s hc hs (edgeRightFace c s hc hs e)) := by
  rintro z ⟨t,rfl⟩
  obtain ⟨a,k,b⟩ := e
  cases a
  · let H := actualOuterFaceHomeo c s hc.1 hs k
    let x : actualOuterCompact c s k := ⟨innerEdgePoint c s k t,(innerEdgePoint_mem c s hc.1 hs k t).2⟩
    have he := Classical.choose_spec (inner_edge_lift_equiv c s hc hs k) b t
    refine ⟨H.symm x,?_⟩
    change exteriorLift c s k (innerSheetPair c s hc hs k b) (H (H.symm x))=innerLift c s b (innerEdgeInput c s hc.1 hs k t)
    rw [H.apply_symm_apply]
    exact he.symm
  · let H := actualOuterFaceHomeo c s hc.1 hs (outerEdgeRight k)
    let x : actualOuterCompact c s (outerEdgeRight k) :=
      ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs _ _ _
        (outerEdgeLeft_ne_right _) (outerEdgeLeft_ne _) (outerEdgeRight_ne _) t).2⟩
    have he := Classical.choose_spec (outer_edge_lift_equiv c s hc hs (outerEdgeLeft k) (outerEdgeRight k) k
      (outerEdgeLeft_ne_right k) (outerEdgeLeft_ne k) (outerEdgeRight_ne k)) b t
    refine ⟨H.symm x,?_⟩
    change exteriorLift c s (outerEdgeRight k) (outerSheetPair c s hc hs k b) (H (H.symm x))=_
    rw [H.apply_symm_apply]
    exact he.symm

theorem actual_edge_face_signs (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    orientedIncidence (faceBaseLabel (edgeLeftFace e)) (edgeFirstLabel e) (edgeLastLabel e)=
      -orientedIncidence (faceBaseLabel (edgeRightFace c s hc hs e)) (edgeFirstLabel e) (edgeLastLabel e) ∧
    orientedIncidence (faceBaseLabel (edgeLeftFace e)) (edgeFirstLabel e) (edgeLastLabel e)≠0 := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · exact actual_inner_edge_reverse k (innerSheetPair c s hc hs k) b
  · exact actual_outer_edge_reverse _ _ _ (outerEdgeLeft_ne_right _) (outerEdgeLeft_ne _) (outerEdgeRight_ne _)
      (outerSheetPair c s hc hs k) b

#print axioms liftedEdge_first_proj
#print axioms liftedEdge_last_proj
#print axioms actual_edge_in_left_face
#print axioms actual_edge_in_right_face
#print axioms actual_edge_face_signs
end ThomasYauInner
