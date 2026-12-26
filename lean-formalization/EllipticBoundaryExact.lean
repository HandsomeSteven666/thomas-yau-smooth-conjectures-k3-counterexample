import EllipticCellularH0
open scoped Topology
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem facePoint_projection_injective (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    Function.Injective (compactEllipticProjection c s ∘ facePoint c s hc hs f) := by
  obtain ⟨a,b⟩ := f
  intro x y h
  cases a with
  | none =>
    exact (triangleHomeo c s hc.1 hs).injective (Subtype.ext (OnePoint.coe_injective h))
  | some i =>
    simp only [Function.comp_apply,facePoint,exteriorLift_projection] at h
    exact (actualOuterFaceHomeo c s hc.1 hs i).injective (Subtype.ext h)

theorem selected_edge_same_projection (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (x : triangleSimplex) (l : Fin 3) (t : unitInterval)
    (h : compactEllipticProjection c s (facePoint c s hc hs f x)=
      compactEllipticProjection c s (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs f l) t)) :
    facePoint c s hc hs f x=liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs f l) t := by
  obtain ⟨y,hy⟩ := selected_boundary_edge_attached c s hc hs f l ⟨t,rfl⟩
  rw [← hy] at h
  exact hy ▸ congrArg (facePoint c s hc hs f) (facePoint_projection_injective c s hc hs f h)

theorem baseEdgePoint_sheet_irrel (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (l : Fin 3) (t : unitInterval) :
    baseEdgePoint c s hc hs (faceBoundaryEdge c s hc hs f l) t =
      baseEdgePoint c s hc hs (faceBoundaryBaseEdge f.1 l) t := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none => rfl
  | some i => fin_cases l <;> rfl

theorem face_boundary_is_three_edges (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    closure (openFaceCell c s hc hs f) \ openFaceCell c s hc hs f =
      ⋃ l : Fin 3, range (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs f l)) := by
  ext z
  constructor
  · rw [actual_face_boundary_exact]
    rintro ⟨x,hx,rfl⟩
    obtain ⟨a,b⟩ := f
    cases a with
    | none =>
      obtain ⟨k,hk⟩ := nonstrictTriangle_innerEdge x hx
      let t := (innerEdgeHomeo k).symm ⟨x.val,hk⟩
      have he := congrArg Subtype.val ((innerEdgeHomeo k).apply_symm_apply ⟨x.val,hk⟩)
      change innerEdgeParam k t=x.val at he
      have hproj : compactEllipticProjection c s (facePoint c s hc hs (none,b) x)=
          compactEllipticProjection c s (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs (none,b) k) t) := by
        rw [liftedEdgePoint_proj]
        change (triangleParam c s x.val : OnePoint ℂ)=(triangleParam c s (innerEdgeParam k t) : OnePoint ℂ)
        rw [he]
      exact mem_iUnion.mpr ⟨k,t,(selected_edge_same_projection c s hc hs (none,b) x k t hproj).symm⟩
    | some i =>
      by_cases h0 : x.val=0
      · let k := outerEdgeLeft i
        have hproj : compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=
            compactEllipticProjection c s (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs (some i,b) 1) edgeZero) := by
          rw [liftedEdgePoint_proj,baseEdgePoint_sheet_irrel]
          change compactEllipticProjection c s (exteriorLift c s i b (actualOuterFaceHomeo c s hc.1 hs i x))=
            outerEdgePoint c s hc.1 hs k edgeZero
          rw [exteriorLift_projection,outerEdgePoint_first]
          change (actualBaryHomeo c s hc.1 hs).onePointCongr ((outerAffineHomeo i).onePointCongr (exteriorTriangleParam x))=_
          rw [exteriorTriangleParam,if_pos h0]
          rfl
        exact mem_iUnion.mpr ⟨1,edgeZero,(selected_edge_same_projection c s hc hs (some i,b) x 1 edgeZero hproj).symm⟩
      · let p := radialInversion x.val
        let q := outerAffine i p
        have hp := radialInversion_mem_exterior x h0
        have hq : q∈outerBaryFace i := (outerAffine_mem i p).mp hp
        have hp0 := outer_projection_formula c s hc hs i b x h0
        rcases outerAffine_boundary i p hp (radialInversion_boundary x h0 hx) with he|⟨j,hij,hj⟩
        · have hbase : (triangleParam c s q : OnePoint ℂ)∈actualInnerCompact c s ∩ actualOuterCompact c s i :=
            ⟨⟨_,triangleParam_mem c s hc.1 hs q he,rfl⟩,Or.inl ⟨_,⟨q,hq,rfl⟩,rfl⟩⟩
          rw [actualInnerOuterEdge_eq c s hc.1 hs,← innerEdgePoint_range c s hc.1 hs] at hbase
          obtain ⟨t,ht⟩ := hbase
          have hproj : compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=
              compactEllipticProjection c s (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs (some i,b) 0) t) := by
            rw [liftedEdgePoint_proj,baseEdgePoint_sheet_irrel]
            change compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=innerEdgePoint c s i t
            exact hp0.trans ht.symm
          exact mem_iUnion.mpr ⟨0,t,(selected_edge_same_projection c s hc hs (some i,b) x 0 t hproj).symm⟩
        · obtain ⟨k,hik,hjk⟩ := remaining_outer_index i j hij
          have hbase : (triangleParam c s q : OnePoint ℂ)∈actualOuterCompact c s i ∩ actualOuterCompact c s j :=
            ⟨Or.inl ⟨_,⟨q,hq,rfl⟩,rfl⟩,Or.inl ⟨_,⟨q,hj,rfl⟩,rfl⟩⟩
          rw [actualOuterOuterEdge_eq c s hc.1 hs i j k hij hik hjk,← outerEdgePoint_range c s hc.1 hs] at hbase
          obtain ⟨t,ht⟩ := hbase
          rcases outer_index_dichotomy k i hik.symm with hkl|hkr
          · have hproj : compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=
                compactEllipticProjection c s (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs (some i,b) 1) t) := by
              rw [liftedEdgePoint_proj,baseEdgePoint_sheet_irrel]
              change compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=outerEdgePoint c s hc.1 hs (outerEdgeLeft i) t
              rw [← hkl]; exact hp0.trans ht.symm
            exact mem_iUnion.mpr ⟨1,t,(selected_edge_same_projection c s hc hs (some i,b) x 1 t hproj).symm⟩
          · have hproj : compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=
                compactEllipticProjection c s (liftedEdgePoint c s hc hs (faceBoundaryEdge c s hc hs (some i,b) 2) t) := by
              rw [liftedEdgePoint_proj,baseEdgePoint_sheet_irrel]
              change compactEllipticProjection c s (facePoint c s hc hs (some i,b) x)=outerEdgePoint c s hc.1 hs (outerEdgeRight i) t
              rw [← hkr]; exact hp0.trans ht.symm
            exact mem_iUnion.mpr ⟨2,t,(selected_edge_same_projection c s hc hs (some i,b) x 2 t hproj).symm⟩
  · intro h
    obtain ⟨l,h⟩ := mem_iUnion.mp h
    refine ⟨?_,?_⟩
    · rw [actual_open_face_closure]
      exact selected_boundary_edge_attached c s hc hs f l h
    · intro ho
      have hs' : z∈actualSkeleton c s hc hs := by
        rw [actualSkeleton_closed_edges]
        exact Or.inr (mem_iUnion.mpr ⟨faceBoundaryEdge c s hc hs f l,h⟩)
      exact ho.2 hs'

#print axioms facePoint_projection_injective
#print axioms face_boundary_is_three_edges
end ThomasYauInner
