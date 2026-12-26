import EllipticBranchProjection
noncomputable section
open Set Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def fiberProjected (c s : ℝ) (x : OnePoint ℂ) : Set (OnePoint (Scaled c s)) :=
  compactEllipticProjection c s ⁻¹' {x}

def liftY (c s : ℝ) (x : ℂ) (y : yFibre c s x) : OnePoint (Scaled c s) :=
  (⟨(x,y.val),y.property⟩ : Scaled c s)

theorem fiberProjected_card_coe (c s : ℝ) (x : ℂ) :
    (fiberProjected c s (x : OnePoint ℂ)).ncard=(yFibre c s x).ncard := by
  symm
  apply Set.ncard_congr (fun y hy => liftY c s x ⟨y,hy⟩)
  · intro y hy
    rfl
  · intro y hy z hz he
    exact congrArg (fun p : Scaled c s => p.val.2) (OnePoint.coe_injective he)
  · intro p hp
    induction p using OnePoint.rec with
    | infty => simp [fiberProjected,compactEllipticProjection] at hp
    | coe p =>
      have hx : p.val.1=x := OnePoint.coe_injective hp
      have hh : p.val.2∈yFibre c s x := by
        change p.val.2^2=scaledQ c s x
        rw [← hx]
        exact p.property
      exact ⟨p.val.2,hh,congrArg (fun u : Scaled c s => (u : OnePoint (Scaled c s))) (Subtype.ext (Prod.ext hx.symm rfl))⟩

theorem fiberProjected_card (c s : ℝ) (x : OnePoint ℂ) :
    (fiberProjected c s x).ncard=if x∈compactBranchSet c s then 1 else 2 := by
  induction x using OnePoint.rec with
  | infty =>
    unfold fiberProjected
    rw [compactEllipticProjection_infty,ncard_singleton,if_pos (show OnePoint.infty∈compactBranchSet c s from Or.inr rfl)]
  | coe x =>
    rw [fiberProjected_card_coe,yFibre_card]
    have h : (x : OnePoint ℂ)∈compactBranchSet c s ↔ x∈branchValues c s := by
      simp [compactBranchSet]
    rw [h]
#print axioms fiberProjected_card
end ThomasYauInner
