import EllipticEdgeOrientation
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

abbrev FaceLabel := Option (Fin 3) × Bool
abbrev EightTriangles := Σ (_ : FaceLabel), triangleSimplex

def facePoint (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0)
    (j : FaceLabel) (x : triangleSimplex) : OnePoint (Scaled c s) :=
  match j.1 with
  | none => innerLift c s j.2 (triangleHomeo c s hc.1 hs x)
  | some i => exteriorLift c s i j.2 (actualOuterFaceHomeo c s hc.1 hs i x)

def eightFaceMap (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    EightTriangles → OnePoint (Scaled c s) := fun z => facePoint c s hc hs z.1 z.2

theorem facePoint_cont (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) (j : FaceLabel) :
    Continuous (facePoint c s hc hs j) := by
  obtain ⟨j,b⟩ := j
  cases j with
  | none =>
    exact OnePoint.continuous_coe.comp ((triangleSheet_cont c s hc.1 b).comp (triangleHomeo c s hc.1 hs).continuous)
  | some i =>
    exact (exteriorLift_cont c s hc hs i b).comp (actualOuterFaceHomeo c s hc.1 hs i).continuous

theorem eightFaceMap_cont (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    Continuous (eightFaceMap c s hc hs) :=
  continuous_sigma (facePoint_cont c s hc hs)

theorem facePoint_injective (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) (j : FaceLabel) :
    Function.Injective (facePoint c s hc hs j) := by
  obtain ⟨j,b⟩ := j
  intro x y h
  have hp := congrArg (compactEllipticProjection c s) h
  cases j with
  | none =>
    exact (triangleHomeo c s hc.1 hs).injective (Subtype.ext (OnePoint.coe_injective hp))
  | some i =>
    simp only [facePoint,exteriorLift_projection] at hp
    exact (actualOuterFaceHomeo c s hc.1 hs i).injective (Subtype.ext hp)

theorem eightFaceMap_surj (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    Function.Surjective (eightFaceMap c s hc hs) := by
  intro z
  have h : z ∈ (Set.range (innerLift c s true) ∪ Set.range (innerLift c s false)) ∪
      (⋃ i : Fin 3, (Set.range (exteriorLift c s i true) ∪ Set.range (exteriorLift c s i false))) := by
    rw [allLiftedFaces_cover c s hc hs]; trivial
  rcases h with h | h
  · rcases h with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨⟨(none,true),(triangleHomeo c s hc.1 hs).symm x⟩,by simp [eightFaceMap,facePoint]⟩
    · exact ⟨⟨(none,false),(triangleHomeo c s hc.1 hs).symm x⟩,by simp [eightFaceMap,facePoint]⟩
  · obtain ⟨i,hi⟩ := mem_iUnion.mp h
    rcases hi with ⟨x,rfl⟩ | ⟨x,rfl⟩
    · exact ⟨⟨(some i,true),(actualOuterFaceHomeo c s hc.1 hs i).symm x⟩,by simp [eightFaceMap,facePoint]⟩
    · exact ⟨⟨(some i,false),(actualOuterFaceHomeo c s hc.1 hs i).symm x⟩,by simp [eightFaceMap,facePoint]⟩

def faceGlueSetoid (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) : Setoid EightTriangles :=
  Setoid.ker (eightFaceMap c s hc hs)

def faceGlueMap (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    Quotient (faceGlueSetoid c s hc hs) → OnePoint (Scaled c s) :=
  Quotient.lift (eightFaceMap c s hc hs) (fun _ _ h => h)

theorem faceGlueMap_cont (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    Continuous (faceGlueMap c s hc hs) :=
  (eightFaceMap_cont c s hc hs).quotient_lift _

theorem faceGlueMap_bij (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    Function.Bijective (faceGlueMap c s hc hs) := by
  constructor
  · intro a b
    induction a using Quotient.inductionOn with | _ a =>
    induction b using Quotient.inductionOn with | _ b =>
    intro hab
    exact Quotient.sound hab
  · intro z
    obtain ⟨a,ha⟩ := eightFaceMap_surj c s hc hs z
    exact ⟨Quotient.mk _ a,ha⟩

/-- Actual compact surface is homeomorphic to the quotient of eight disjoint
    closed triangles by equality of the geometric lift points. -/
def eightFaceQuotientHomeo (c s : ℝ) (hc : c ∈ Ioo (0:ℝ) 1) (hs : s≠0) :
    Quotient (faceGlueSetoid c s hc hs) ≃ₜ OnePoint (Scaled c s) := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  exact ((faceGlueMap_cont c s hc hs).isClosedEmbedding (faceGlueMap_bij c s hc hs).1).isEmbedding.toHomeomorphOfSurjective
    (faceGlueMap_bij c s hc hs).2

#print axioms facePoint_injective
#print axioms eightFaceMap_surj
#print axioms eightFaceQuotientHomeo
end ThomasYauInner
