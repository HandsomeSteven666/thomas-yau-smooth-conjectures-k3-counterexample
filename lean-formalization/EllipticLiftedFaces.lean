import EllipticOuterLift
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem exteriorLifts_cover (c s : ℝ) (i : Fin 3) :
    Set.range (exteriorLift c s i true) ∪ Set.range (exteriorLift c s i false)=
      compactEllipticProjection c s ⁻¹' actualOuterCompact c s i := by
  ext p
  constructor
  · rintro (⟨x,rfl⟩|⟨x,rfl⟩) <;> rw [mem_preimage,exteriorLift_projection] <;> exact x.property
  · intro hp
    induction p using OnePoint.rec with
    | infty =>
      exact Or.inl ⟨⟨OnePoint.infty,Or.inr rfl⟩,rfl⟩
    | coe p =>
      have hx : p.val.1∈actualOuterFace c s i := by
        change (p.val.1 : OnePoint ℂ)∈actualOuterCompact c s i at hp
        rcases hp with ⟨q,hq,he⟩|hp
        · exact (OnePoint.coe_injective he) ▸ hq
        · exact False.elim (OnePoint.coe_ne_infty _ hp)
      let x : actualOuterCompact c s i := ⟨p.val.1,Or.inl ⟨p.val.1,hx,rfl⟩⟩
      have hy : p.val.2^2=exteriorRoot c s i p.val.1^2 := by rw [exteriorRoot_sq]; exact p.property
      rcases (square_fiber_exact _ _).mp hy with h|h
      · exact Or.inl ⟨x,congrArg (fun z : Scaled c s => (z : OnePoint (Scaled c s))) (Subtype.ext (Prod.ext rfl h.symm))⟩
      · exact Or.inr ⟨x,congrArg (fun z : Scaled c s => (z : OnePoint (Scaled c s))) (Subtype.ext (Prod.ext rfl h.symm))⟩

theorem exteriorLifts_intersection (c s : ℝ) (i : Fin 3) :
    Set.range (exteriorLift c s i true) ∩ Set.range (exteriorLift c s i false)=
      compactEllipticProjection c s ⁻¹' (actualOuterCompact c s i ∩ compactBranchSet c s) := by
  ext p
  constructor
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    have hxP : x.val=compactEllipticProjection c s p := (exteriorLift_projection c s i true x).symm.trans (congrArg _ hx)
    have hyP : y.val=compactEllipticProjection c s p := (exteriorLift_projection c s i false y).symm.trans (congrArg _ hy)
    have he : x=y := Subtype.ext (hxP.trans hyP.symm)
    subst y
    refine ⟨hxP ▸ x.property,?_⟩
    rw [← hxP]
    obtain ⟨x,hx'⟩ := x
    induction x using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe x =>
      have hh : exteriorRoot c s i x= -exteriorRoot c s i x := congrArg (fun z : Scaled c s => z.val.2)
        (OnePoint.coe_injective (hx.trans hy.symm))
      have hz : exteriorRoot c s i x=0 := by linear_combination hh/2
      have hq : scaledQ c s x=0 := by rw [← exteriorRoot_sq c s i,hz]; norm_num
      exact Or.inl ⟨x,(scaledQ_zero c s x).mp hq,rfl⟩
  · rintro ⟨h1,h2⟩
    have h1' : p∈Set.range (exteriorLift c s i true) ∪ Set.range (exteriorLift c s i false) :=
      (exteriorLifts_cover c s i).symm ▸ h1
    rcases h1' with ⟨x,rfl⟩|⟨x,rfl⟩
    · have hP := h2
      rw [exteriorLift_projection] at hP
      exact ⟨⟨x,rfl⟩,⟨x,by
        obtain ⟨x,hx⟩ := x
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x =>
          have hb : x∈branchValues c s := by simpa [compactBranchSet] using hP
          have hr : exteriorRoot c s i x=0 := pow_eq_zero ((exteriorRoot_sq c s i x).trans ((scaledQ_zero c s x).mpr hb))
          exact congrArg (fun z : Scaled c s => (z : OnePoint (Scaled c s)))
            (Subtype.ext (Prod.ext rfl (by change -exteriorRoot c s i x=exteriorRoot c s i x; rw [hr,neg_zero])))⟩⟩
    · have hP := h2
      rw [exteriorLift_projection] at hP
      exact ⟨⟨x,by
        obtain ⟨x,hx⟩ := x
        induction x using OnePoint.rec with
        | infty => rfl
        | coe x =>
          have hb : x∈branchValues c s := by simpa [compactBranchSet] using hP
          have hr : exteriorRoot c s i x=0 := pow_eq_zero ((exteriorRoot_sq c s i x).trans ((scaledQ_zero c s x).mpr hb))
          exact congrArg (fun z : Scaled c s => (z : OnePoint (Scaled c s)))
            (Subtype.ext (Prod.ext rfl (by change exteriorRoot c s i x= -exteriorRoot c s i x; rw [hr,neg_zero])))⟩,⟨x,rfl⟩⟩

#print axioms exteriorLifts_cover
#print axioms exteriorLifts_intersection
end ThomasYauInner
