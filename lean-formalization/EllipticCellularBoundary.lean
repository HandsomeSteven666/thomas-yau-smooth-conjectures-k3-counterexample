import EllipticVertexLabels
open scoped Topology BigOperators
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def faceBoundaryEdge (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) (l : Fin 3) : EdgeLabel :=
  match f.1 with
  | none => (false,l,f.2)
  | some i =>
    if l=0 then (false,i,(innerSheetPair c s hc hs i).symm f.2)
    else let k := if l=1 then outerEdgeLeft i else outerEdgeRight i
         (true,k, if i=outerEdgeLeft k then f.2 else (outerSheetPair c s hc hs k).symm f.2)

theorem outer_index_dichotomy (i k : Fin 3) (hk : i≠k) :
    i=outerEdgeLeft k ∨ i=outerEdgeRight k := by
  fin_cases i <;> fin_cases k <;> first | contradiction | decide

theorem selected_boundary_edge_attached (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (l : Fin 3) :
    range (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs f l)) ⊆ range (facePoint c s hc hs f) := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none => exact actual_edge_in_left_face c s hc hs (false,l,b)
  | some i =>
    by_cases hl : l=0
    · let e : EdgeLabel := (false,i,(innerSheetPair c s hc hs i).symm b)
      have he : edgeRightFace c s hc hs e=(some i,b) := by simp [edgeRightFace,e]
      have hh := actual_edge_in_right_face c s hc hs e
      rw [he] at hh
      simpa [faceBoundaryEdge,hl,e] using hh
    · let k := if l=1 then outerEdgeLeft i else outerEdgeRight i
      have hik : i≠k := by dsimp [k]; split <;> first | exact Ne.symm (outerEdgeLeft_ne i) | exact Ne.symm (outerEdgeRight_ne i)
      by_cases hi : i=outerEdgeLeft k
      · let e : EdgeLabel := (true,k,b)
        have he : edgeLeftFace e=(some i,b) := by simp [edgeLeftFace,e,← hi]
        have hh := actual_edge_in_left_face c s hc hs e
        rw [he] at hh
        change range (liftedEdgePoint c s hc hs (if l=0 then _ else (true,k,if i=outerEdgeLeft k then b else (outerSheetPair c s hc hs k).symm b))) ⊆ _
        rw [if_neg hl,if_pos hi]
        exact hh
      · have hir : i=outerEdgeRight k := (outer_index_dichotomy i k hik).resolve_left hi
        let e : EdgeLabel := (true,k,(outerSheetPair c s hc hs k).symm b)
        have he : edgeRightFace c s hc hs e=(some i,b) := by simp [edgeRightFace,e,← hir]
        have hh := actual_edge_in_right_face c s hc hs e
        rw [he] at hh
        change range (liftedEdgePoint c s hc hs (if l=0 then _ else (true,k,if i=outerEdgeLeft k then b else (outerSheetPair c s hc hs k).symm b))) ⊆ _
        rw [if_neg hl,if_neg hi]
        exact hh

def edgeBoundary (e : EdgeLabel) (v : Fin 4) : ℤ :=
  if v=edgeLastLabel e then 1 else if v=edgeFirstLabel e then -1 else 0

def faceBoundarySign (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) (l : Fin 3) : ℤ :=
  orientedIncidence (faceBaseLabel f) (edgeFirstLabel (faceBoundaryEdge c s hc hs f l))
    (edgeLastLabel (faceBoundaryEdge c s hc hs f l))

def faceBoundaryBaseEdge (a : Option (Fin 3)) (l : Fin 3) : EdgeLabel :=
  match a with
  | none => (false,l,false)
  | some i => if l=0 then (false,i,false)
    else (true,if l=1 then outerEdgeLeft i else outerEdgeRight i,false)

theorem selected_edge_first_base (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (l : Fin 3) :
    edgeFirstLabel (faceBoundaryEdge c s hc hs f l)=edgeFirstLabel (faceBoundaryBaseEdge f.1 l) := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none => rfl
  | some i => fin_cases l <;> rfl

theorem selected_edge_last_base (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (l : Fin 3) :
    edgeLastLabel (faceBoundaryEdge c s hc hs f l)=edgeLastLabel (faceBoundaryBaseEdge f.1 l) := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none => rfl
  | some i => fin_cases l <;> rfl

theorem base_face_vertex_cancellation (a : Option (Fin 3)) (v : Fin 4) :
    ∑ l : Fin 3, orientedIncidence (faceBaseLabel (a,false))
      (edgeFirstLabel (faceBoundaryBaseEdge a l)) (edgeLastLabel (faceBoundaryBaseEdge a l)) *
      edgeBoundary (faceBoundaryBaseEdge a l) v=0 := by
  cases a with
  | none => fin_cases v <;> decide
  | some i => fin_cases i <;> fin_cases v <;> decide

theorem faceBoundary_vertex_cancellation (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (v : Fin 4) :
    ∑ l : Fin 3, faceBoundarySign c s hc hs f l * edgeBoundary (faceBoundaryEdge c s hc hs f l) v=0 := by
  simp only [faceBoundarySign,edgeBoundary,selected_edge_first_base,selected_edge_last_base]
  exact base_face_vertex_cancellation f.1 v

abbrev VertexChain := Fin 4 → ℤ
abbrev EdgeChain := EdgeLabel → ℤ
abbrev FaceChain := FaceLabel → ℤ

def cellularD1 (u : EdgeChain) : VertexChain := fun v => ∑ e : EdgeLabel, u e * edgeBoundary e v

def cellularFaceGenerator (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) : EdgeChain :=
  fun e => ∑ l : Fin 3, if e=faceBoundaryEdge c s hc hs f l then faceBoundarySign c s hc hs f l else 0

def cellularD2 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (u : FaceChain) : EdgeChain :=
  fun e => ∑ f : FaceLabel, u f * cellularFaceGenerator c s hc hs f e

theorem cellularD1_face_zero (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    cellularD1 (cellularFaceGenerator c s hc hs f)=0 := by
  funext v
  unfold cellularD1 cellularFaceGenerator
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  exact faceBoundary_vertex_cancellation c s hc hs f v

theorem cellularD1_D2_zero (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (u : FaceChain) :
    cellularD1 (cellularD2 c s hc hs u)=0 := by
  funext v
  unfold cellularD1 cellularD2
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  have hz (f : FaceLabel) : ∑ e : EdgeLabel, cellularFaceGenerator c s hc hs f e * edgeBoundary e v=0 :=
    congrFun (cellularD1_face_zero c s hc hs f) v
  simp [hz]

#print axioms selected_boundary_edge_attached
#print axioms faceBoundary_vertex_cancellation
#print axioms cellularD1_D2_zero
end ThomasYauInner
