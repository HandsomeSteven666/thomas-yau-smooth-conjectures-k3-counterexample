import EllipticEightFaceQuotient
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem innerEdgePoint_range (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    range (innerEdgePoint c s i) = actualInnerEdge c s hc hs i := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨(innerEdgeParam i t : OnePoint (ℝ × ℝ)),⟨_,innerEdgeParam_mem i t,rfl⟩,rfl⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    let t := (innerEdgeHomeo i).symm ⟨z,hz⟩
    have he := congrArg Subtype.val ((innerEdgeHomeo i).apply_symm_apply ⟨z,hz⟩)
    change innerEdgeParam i t=z at he
    exact ⟨t,congrArg (fun x => (triangleParam c s x : OnePoint ℂ)) he⟩

theorem outerEdgePoint_range (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) :
    range (outerEdgePoint c s hc hs k) = actualOuterEdge c s hc hs k := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨outerEdgeParam k t,(outerEdgeHomeo k t).property,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    let t := (outerEdgeHomeo k).symm ⟨z,hz⟩
    have he := congrArg Subtype.val ((outerEdgeHomeo k).apply_symm_apply ⟨z,hz⟩)
    change outerEdgeParam k t=z at he
    exact ⟨t,congrArg ((actualBaryHomeo c s hc hs).onePointCongr) he⟩

/-- Every collision between the actual inner and exterior face is a point on
    their unique common base edge. The matching lift follows from R83. -/
theorem inner_outer_face_collision (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i : Fin 3) (b d : Bool) (x : branchTriangle c s) (y : actualOuterCompact c s i)
    (h : innerLift c s b x = exteriorLift c s i d y) :
    ∃ t : unitInterval, x=innerEdgeInput c s hc.1 hs i t ∧
      y=⟨innerEdgePoint c s i t,(innerEdgePoint_mem c s hc.1 hs i t).2⟩ := by
  have he := congrArg (compactEllipticProjection c s) h
  rw [innerLift_projection,exteriorLift_projection] at he
  have hm : (x.val : OnePoint ℂ) ∈ actualInnerCompact c s ∩ actualOuterCompact c s i :=
    ⟨⟨_,x.property,rfl⟩,he.symm ▸ y.property⟩
  rw [actualInnerOuterEdge_eq c s hc.1 hs,← innerEdgePoint_range c s hc.1 hs] at hm
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,Subtype.ext (OnePoint.coe_injective ht.symm),Subtype.ext (ht.trans he).symm⟩

theorem outer_outer_face_collision (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (b d : Bool) (x : actualOuterCompact c s i) (y : actualOuterCompact c s j)
    (h : exteriorLift c s i b x = exteriorLift c s j d y) :
    ∃ t : unitInterval,
      x=⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).1⟩ ∧
      y=⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).2⟩ := by
  have he := congrArg (compactEllipticProjection c s) h
  rw [exteriorLift_projection,exteriorLift_projection] at he
  have hm : x.val ∈ actualOuterCompact c s i ∩ actualOuterCompact c s j :=
    ⟨x.property,he.symm ▸ y.property⟩
  rw [actualOuterOuterEdge_eq c s hc.1 hs i j k hij hik hjk,← outerEdgePoint_range c s hc.1 hs] at hm
  obtain ⟨t,ht⟩ := hm
  exact ⟨t,Subtype.ext ht.symm,Subtype.ext (ht.trans he).symm⟩

theorem inner_same_face_collision_branch (c s : ℝ) (x y : branchTriangle c s)
    (b d : Bool) (hbd : b≠d) (h : innerLift c s b x = innerLift c s d y) :
    x=y ∧ x.val∈branchValues c s := by
  have he := congrArg (compactEllipticProjection c s) h
  rw [innerLift_projection, innerLift_projection] at he
  have hxy : x=y := Subtype.ext (OnePoint.coe_injective he)
  subst y
  refine ⟨rfl,?_⟩
  by_contra hn
  exact hbd (innerLift_separated c s x hn b d h)

theorem outer_same_face_collision_branch (c s : ℝ) (i : Fin 3) (x y : actualOuterCompact c s i)
    (b d : Bool) (hbd : b≠d) (h : exteriorLift c s i b x = exteriorLift c s i d y) :
    x=y ∧ x.val∈compactBranchSet c s := by
  have he := congrArg (compactEllipticProjection c s) h
  rw [exteriorLift_projection, exteriorLift_projection] at he
  have hxy : x=y := Subtype.ext he
  subst y
  refine ⟨rfl,?_⟩
  by_contra hn
  exact hbd (exteriorLift_separated c s i x hn b d h)

#print axioms inner_outer_face_collision
#print axioms outer_outer_face_collision
#print axioms inner_same_face_collision_branch
#print axioms outer_same_face_collision_branch
end ThomasYauInner
