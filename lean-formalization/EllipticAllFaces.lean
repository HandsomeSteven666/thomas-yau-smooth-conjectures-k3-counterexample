import EllipticLiftedFaces
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def innerLift (c s : ℝ) (b : Bool) (x : branchTriangle c s) : OnePoint (Scaled c s) :=
  (triangleSheet c s b x : OnePoint (Scaled c s))

theorem innerLift_projection (c s : ℝ) (b : Bool) (x : branchTriangle c s) :
    compactEllipticProjection c s (innerLift c s b x)=(x.val : OnePoint ℂ) := rfl

theorem innerLifts_cover (c s : ℝ) :
    Set.range (innerLift c s true) ∪ Set.range (innerLift c s false)=
      compactEllipticProjection c s ⁻¹' actualInnerCompact c s := by
  ext p
  constructor
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact ⟨_,x.property,rfl⟩
  · intro hp
    induction p using OnePoint.rec with
    | infty =>
      change OnePoint.infty∈((↑) '' branchTriangle c s : Set (OnePoint ℂ)) at hp
      simp at hp
    | coe p =>
      have h : p.val.1∈branchTriangle c s := by
        change (p.val.1 : OnePoint ℂ)∈((↑) '' branchTriangle c s : Set (OnePoint ℂ)) at hp
        simpa using hp
      have hh : p∈Set.range (triangleSheet c s true)∪Set.range (triangleSheet c s false) :=
        (triangleSheets_cover c s).symm ▸ h
      rcases hh with ⟨x,hx⟩|⟨x,hx⟩
      · exact Or.inl ⟨x,congrArg (fun z : Scaled c s => (z : OnePoint (Scaled c s))) hx⟩
      · exact Or.inr ⟨x,congrArg (fun z : Scaled c s => (z : OnePoint (Scaled c s))) hx⟩

theorem allLiftedFaces_cover (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    (Set.range (innerLift c s true) ∪ Set.range (innerLift c s false)) ∪
      (⋃ i : Fin 3, (Set.range (exteriorLift c s i true) ∪ Set.range (exteriorLift c s i false)))=univ := by
  simp only [innerLifts_cover,exteriorLifts_cover]
  rw [← preimage_iUnion,← preimage_union,actualBaseFaces_cover c s hc.1 hs,preimage_univ]

#print axioms allLiftedFaces_cover
end ThomasYauInner
