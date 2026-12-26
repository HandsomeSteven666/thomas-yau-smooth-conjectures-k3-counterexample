import EllipticTriangleFace
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def triangleSheet (c s : ℝ) (positive : Bool) : branchTriangle c s→Scaled c s :=
  fun x => ⟨(x.val,if positive then triangleRoot c s x.val else -triangleRoot c s x.val),by
    cases positive <;> simp [triangleRoot_sq,scaledQ]⟩

theorem triangleSheet_cont (c s : ℝ) (hc : 0<c) (positive : Bool) : Continuous (triangleSheet c s positive) := by
  have hh := continuousOn_iff_continuous_restrict.mp (triangleRoot_cont c s hc)
  cases positive
  · exact (continuous_subtype_val.prodMk hh.neg).subtype_mk _
  · exact (continuous_subtype_val.prodMk hh).subtype_mk _

theorem triangleSimplex_compact : IsCompact triangleSimplex := by
  have hc : IsClosed triangleSimplex :=
    ((isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const)))
  have hK : IsCompact (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  exact hK.of_isClosed_subset hc (fun p hp => ⟨⟨hp.1,by linarith [hp.2.1,hp.2.2]⟩,
    ⟨hp.2.1,by linarith [hp.1,hp.2.2]⟩⟩)

def triangleSheetHomeo (c s : ℝ) (hc : 0<c) (hs : s≠0) (positive : Bool) :
    triangleSimplex ≃ₜ Set.range (triangleSheet c s positive) := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  let H := triangleHomeo c s hc hs
  let f := triangleSheet c s positive
  let g : triangleSimplex→Set.range f := fun x => ⟨f (H x),⟨H x,rfl⟩⟩
  have hg : Continuous g := ((triangleSheet_cont c s hc positive).comp H.continuous).subtype_mk _
  have hi : Function.Injective g := by
    intro x y h
    apply H.injective
    exact Subtype.ext (congrArg (fun p : Set.range f => p.val.val.1) h)
  have hsur : Function.Surjective g := by
    rintro ⟨p,x,rfl⟩
    exact ⟨H.symm x,Subtype.ext (congrArg f (H.apply_symm_apply x))⟩
  exact (hg.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hsur

theorem triangleSheets_cover (c s : ℝ) :
    Set.range (triangleSheet c s true) ∪ Set.range (triangleSheet c s false) =
      {p : Scaled c s | p.val.1∈branchTriangle c s} := by
  ext p
  constructor
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> exact x.property
  · intro hp
    have he : p.val.2^2=triangleRoot c s p.val.1^2 := by rw [triangleRoot_sq]; exact p.property
    rcases (square_fiber_exact _ _).mp he with hh|hh
    · exact Or.inl ⟨⟨p.val.1,hp⟩,Subtype.ext (Prod.ext rfl hh.symm)⟩
    · exact Or.inr ⟨⟨p.val.1,hp⟩,Subtype.ext (Prod.ext rfl hh.symm)⟩

theorem triangleSheets_intersection (c s : ℝ) :
    Set.range (triangleSheet c s true) ∩ Set.range (triangleSheet c s false) =
      {p : Scaled c s | p.val.1∈branchTriangle c s ∧ p.val.1∈branchValues c s} := by
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hxy : x=y := Subtype.ext (congrArg (fun z : Scaled c s => z.val.1) (hx.trans hy.symm))
    subst y
    have he : triangleRoot c s x.val= -triangleRoot c s x.val :=
      congrArg (fun z : Scaled c s => z.val.2) (hx.trans hy.symm)
    have hz : triangleRoot c s x.val=0 := by linear_combination he/2
    have hh : scaledQ c s x.val=0 := by rw [← triangleRoot_sq,hz]; norm_num
    rw [← hx]
    exact ⟨x.property,(scaledQ_zero c s x.val).mp hh⟩
  · rintro ⟨hx,hb⟩
    have hq := (scaledQ_zero c s p.val.1).mpr hb
    have hp : p.val.2=0 := pow_eq_zero (p.property.trans hq)
    have hroot : triangleRoot c s p.val.1=0 := pow_eq_zero ((triangleRoot_sq c s p.val.1).trans hq)
    have h1 : triangleSheet c s true ⟨p.val.1,hx⟩=p := Subtype.ext (Prod.ext rfl (hroot.trans hp.symm))
    have h2 : triangleSheet c s false ⟨p.val.1,hx⟩=p := Subtype.ext (Prod.ext rfl (by
      change -triangleRoot c s p.val.1=p.val.2
      rw [hroot,hp,neg_zero]))
    exact ⟨⟨_,h1⟩,⟨_,h2⟩⟩

#print axioms triangleSheetHomeo
#print axioms triangleSheets_cover
#print axioms triangleSheets_intersection
end ThomasYauInner
