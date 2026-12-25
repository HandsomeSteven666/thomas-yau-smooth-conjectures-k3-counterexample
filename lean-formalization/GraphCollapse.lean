import GraphHomeo
open scoped Topology

noncomputable section
namespace ThomasYauProjection
open Set
abbrev PetalParams := Fin 3 × unitInterval
def petalCenter (p : PetalParams) : Prop := p.1=0 ∨ p.2=0 ∨ p.2=1
def PetalRel (p q : PetalParams) : Prop := p=q ∨ (petalCenter p ∧ petalCenter q)
def petalSetoid : Setoid PetalParams where
  r := PetalRel
  iseqv := {
    refl := fun p => Or.inl rfl
    symm := fun h => h.elim (fun he => Or.inl he.symm) (fun hp => Or.inr ⟨hp.2,hp.1⟩)
    trans := by
      intro a b c hab hbc
      rcases hab with rfl|hab
      · exact hbc
      rcases hbc with rfl|hbc
      · exact Or.inr hab
      · exact Or.inr ⟨hab.1,hbc.2⟩ }
abbrev ActualBouquet := Quotient petalSetoid
def petalMk (p : PetalParams) : ActualBouquet := Quotient.mk petalSetoid p
def petalOrigin : ActualBouquet := petalMk (0,0)
theorem petalMk_eq_center (p : PetalParams) : petalMk p = petalOrigin ↔ petalCenter p := by
  constructor
  · intro h
    have h' := Quotient.exact h
    rcases h' with he|hc
    · rw [he]; exact Or.inl rfl
    · exact hc.1
  · intro h
    apply Quotient.sound
    exact Or.inr ⟨h,Or.inl rfl⟩
def thetaParam (p : SixIntervals) : PetalParams :=
  (p.1.1, ⟨if p.1.2 then 1-(p.2:ℝ)/2 else (p.2:ℝ)/2, by
    split <;> constructor <;> linarith [p.2.property.1,p.2.property.2]⟩)
theorem thetaParam_cont : Continuous thetaParam := by
  apply continuous_prod_of_discrete_left.mpr
  rintro ⟨i,s⟩
  cases s <;> unfold thetaParam <;> simp only [Prod.fst,Prod.snd,Bool.false_eq_true,if_false,if_true]
  · exact continuous_const.prodMk ((continuous_subtype_val.div_const 2).subtype_mk _)
  · exact continuous_const.prodMk ((continuous_const.sub (continuous_subtype_val.div_const 2)).subtype_mk _)
theorem thetaParam_respects {p q : SixIntervals} (h : GraphRel p q) :
    PetalRel (thetaParam p) (thetaParam q) := by
  rcases p with ⟨⟨i,s⟩,t⟩
  rcases q with ⟨⟨j,r⟩,u⟩
  rcases h with ⟨rfl,h|h⟩
  · rcases h with ⟨ht,hs⟩
    change t=0 at ht
    subst t
    right
    cases s <;> cases r <;> simp [petalCenter,thetaParam]
  · rcases h with ⟨rfl,h|h⟩
    · cases h; exact Or.inl rfl
    · left
      have ht : t=1 := h
      subst t
      cases s <;> cases r <;> norm_num [thetaParam]
def collapseHorizontal : SixEdgeGraph → ActualBouquet :=
  Quotient.lift (petalMk ∘ thetaParam) (fun _ _ h => Quotient.sound (thetaParam_respects h))
theorem collapseHorizontal_cont : Continuous collapseHorizontal :=
  continuous_quot_lift _ (continuous_quot_mk.comp thetaParam_cont)
theorem collapseHorizontal_surj : Function.Surjective collapseHorizontal := by
  intro z
  refine Quotient.inductionOn z ?_
  rintro ⟨i,t⟩
  by_cases ht : (t:ℝ)≤1/2
  · let u : unitInterval := ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩
    refine ⟨Quotient.mk graphSetoid ((i,false),u),?_⟩
    apply Quotient.sound
    left
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change 2*(t:ℝ)/2=(t:ℝ)
    ring
  · let u : unitInterval := ⟨2*(1-(t:ℝ)),by constructor <;> linarith [t.property.1,t.property.2]⟩
    refine ⟨Quotient.mk graphSetoid ((i,true),u),?_⟩
    apply Quotient.sound
    left
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change 1-2*(1-(t:ℝ))/2=(t:ℝ)
    ring
theorem collapseHorizontal_center_iff (p : SixIntervals) :
    collapseHorizontal (Quotient.mk graphSetoid p)=petalOrigin ↔ p.1.1=0 ∨ p.2=0 := by
  change petalMk (thetaParam p)=petalOrigin ↔ _
  rw [petalMk_eq_center]
  rcases p with ⟨⟨i,s⟩,t⟩
  cases s <;> simp only [thetaParam,petalCenter,Bool.false_eq_true,if_false,if_true]
  all_goals
    constructor
    · rintro (h|h|h)
      · exact Or.inl h
      · right
        apply Subtype.ext
        have hh := congrArg (fun x : unitInterval => (x:ℝ)) h
        simp at hh ⊢
        first | exact hh | linarith [t.property.1,t.property.2]
      · right
        apply Subtype.ext
        have hh := congrArg (fun x : unitInterval => (x:ℝ)) h
        simp at hh ⊢
        first | exact hh | linarith [t.property.1,t.property.2]
    · rintro (h|h)
      · exact Or.inl h
      · subst t
        simp

def actualLiftedTreeCollapse (c : ℝ) (hc : 0<c) : Over c (Tree c) → ActualBouquet :=
  collapseHorizontal ∘ (actualGraphHomeo c hc).symm
theorem actualLiftedTreeCollapse_cont (c : ℝ) (hc : 0<c) :
    Continuous (actualLiftedTreeCollapse c hc) :=
  collapseHorizontal_cont.comp (actualGraphHomeo c hc).symm.continuous
theorem actualLiftedTreeCollapse_surj (c : ℝ) (hc : 0<c) :
    Function.Surjective (actualLiftedTreeCollapse c hc) :=
  collapseHorizontal_surj.comp (actualGraphHomeo c hc).symm.surjective
#print axioms collapseHorizontal_cont
#print axioms collapseHorizontal_surj
#print axioms collapseHorizontal_center_iff
#print axioms actualLiftedTreeCollapse_cont
#print axioms actualLiftedTreeCollapse_surj
end ThomasYauProjection
end
