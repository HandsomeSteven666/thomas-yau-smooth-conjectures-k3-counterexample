import EllipticEdgeIntervals
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def actualInnerEdge (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) : Set (OnePoint ℂ) :=
  (actualBaryHomeo c s hc hs).onePointCongr '' ((↑) '' innerEdge i)
def actualOuterEdge (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) : Set (OnePoint ℂ) :=
  (actualBaryHomeo c s hc hs).onePointCongr '' outerEdge k

theorem actualBary_innerImage (c s : ℝ) (hc : 0<c) (hs : s≠0) :
    (actualBaryHomeo c s hc hs).onePointCongr '' ((↑) '' triangleSimplex) = actualInnerCompact c s := by
  ext p
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨triangleParam c s x,triangleParam_mem c s hc hs x hx,rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨(triangleInverse c s x : OnePoint (ℝ × ℝ)),⟨_,triangleInverse_mem c s hc hs x hx,rfl⟩,
      congrArg (fun z : ℂ => (z : OnePoint ℂ)) ((actualBaryHomeo c s hc hs).apply_symm_apply x)⟩

theorem actualBary_outerImage (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    (actualBaryHomeo c s hc hs).onePointCongr '' outerBaryCompact i = actualOuterCompact c s i := by
  ext p
  constructor
  · rintro ⟨x,hx,rfl⟩
    rcases hx with ⟨z,hz,rfl⟩|hx
    · exact Or.inl ⟨triangleParam c s z,⟨z,hz,rfl⟩,rfl⟩
    · have hx' : x=OnePoint.infty := hx
      subst x; exact Or.inr rfl
  · rintro (⟨z,⟨x,hx,rfl⟩,rfl⟩|hp)
    · exact ⟨(x : OnePoint (ℝ × ℝ)),Or.inl ⟨x,hx,rfl⟩,rfl⟩
    · have hp' : p=OnePoint.infty := hp
      subst p
      exact ⟨OnePoint.infty,Or.inr rfl,rfl⟩

theorem actualInnerOuterEdge_eq (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    actualInnerCompact c s ∩ actualOuterCompact c s i=actualInnerEdge c s hc hs i := by
  let H := (actualBaryHomeo c s hc hs).onePointCongr
  rw [← actualBary_innerImage c s hc hs,← actualBary_outerImage c s hc hs i,
    ← image_inter H.injective,compact_inner_outer_intersection]
  rfl

theorem actualOuterOuterEdge_eq (c s : ℝ) (hc : 0<c) (hs : s≠0) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    actualOuterCompact c s i ∩ actualOuterCompact c s j=actualOuterEdge c s hc hs k := by
  let H := (actualBaryHomeo c s hc hs).onePointCongr
  rw [← actualBary_outerImage c s hc hs i,← actualBary_outerImage c s hc hs j,
    ← image_inter H.injective,compact_outer_outer_intersection i j k hij hik hjk]
  rfl

theorem actualInnerEdge_interval (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    Nonempty (unitInterval ≃ₜ actualInnerEdge c s hc hs i) := by
  let H := (actualBaryHomeo c s hc hs).onePointCongr
  let f : innerEdge i → OnePoint ℂ := fun p => H (p.val : OnePoint (ℝ × ℝ))
  have he : IsEmbedding f := H.isEmbedding.comp (OnePoint.isOpenEmbedding_coe.isEmbedding.comp IsEmbedding.subtypeVal)
  have hr : Set.range f=actualInnerEdge c s hc hs i := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.val,⟨z.val,z.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  exact ⟨(innerEdgeHomeo i).trans (he.toHomeomorph.trans (Homeomorph.setCongr hr))⟩

theorem actualOuterEdge_interval (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) :
    Nonempty (unitInterval ≃ₜ actualOuterEdge c s hc hs k) := by
  let H := (actualBaryHomeo c s hc hs).onePointCongr
  let f : outerEdge k → OnePoint ℂ := fun p => H p.val
  have he : IsEmbedding f := H.isEmbedding.comp IsEmbedding.subtypeVal
  have hr : Set.range f=actualOuterEdge c s hc hs k := by
    ext p
    constructor
    · rintro ⟨z,rfl⟩; exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩; exact ⟨⟨z,hz⟩,rfl⟩
  exact ⟨(outerEdgeHomeo k).trans (he.toHomeomorph.trans (Homeomorph.setCongr hr))⟩

#print axioms actualInnerOuterEdge_eq
#print axioms actualOuterOuterEdge_eq
#print axioms actualInnerEdge_interval
#print axioms actualOuterEdge_interval
end ThomasYauInner
