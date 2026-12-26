import InnerReplacementBoundary
open scoped Topology
noncomputable section
open Set Metric Topology
namespace ThomasYauGlue
variable {A B X : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X] [T2Space X]
variable (f : A→X) (g : B→X)

def diskGlueMap : A ⊕ B→X := Sum.elim f g

def glueRel {S : Type*} (i : S→A) (j : S→B) : A ⊕ B→A ⊕ B→Prop
  | .inl p,.inl q => p=q
  | .inr p,.inr q => p=q
  | .inl p,.inr q => ∃ w, i w=p ∧ j w=q
  | .inr p,.inl q => ∃ w, i w=q ∧ j w=p

theorem diskGlue_eq {S : Type*} (i : S→A) (j : S→B)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hcross : ∀ p q, f p=g q ↔ ∃ w, i w=p ∧ j w=q)
    (p q : A⊕B) : diskGlueMap f g p=diskGlueMap f g q ↔ glueRel i j p q := by
  cases p <;> cases q
  · exact hf.eq_iff
  · exact hcross _ _
  · exact eq_comm.trans (hcross _ _)
  · exact hg.eq_iff

def diskGlueHomeo [CompactSpace A] [CompactSpace B] {S : Type*} (i : S→A) (j : S→B)
    (hfc : Continuous f) (hgc : Continuous g)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hcross : ∀ p q, f p=g q ↔ ∃ w, i w=p ∧ j w=q) :
    Quot (glueRel i j) ≃ₜ (Set.range f∪Set.range g : Set X) := by
  let h : A⊕B→(Set.range f∪Set.range g : Set X) := fun p => ⟨diskGlueMap f g p,by cases p <;> simp [diskGlueMap]⟩
  let k : Quot (glueRel i j)→(Set.range f∪Set.range g : Set X) :=
    Quot.lift h (fun p q hpq => Subtype.ext ((diskGlue_eq f g i j hf hg hcross p q).mpr hpq))
  have hk : Continuous k := continuous_quot_lift _ ((hfc.sumElim hgc).subtype_mk _)
  have hki : Function.Injective k := by
    intro p q
    induction p using Quot.ind with
    | mk p =>
      induction q using Quot.ind with
      | mk q =>
        intro heq
        exact Quot.sound ((diskGlue_eq f g i j hf hg hcross p q).mp (by simpa [k,h] using congrArg Subtype.val heq))
  have hks : Function.Surjective k := by
    rintro ⟨m,hm⟩
    rcases hm with ⟨p,hp⟩|⟨q,hq⟩
    · exact ⟨Quot.mk _ (Sum.inl p),Subtype.ext (by simpa [k,h,diskGlueMap] using hp)⟩
    · exact ⟨Quot.mk _ (Sum.inr q),Subtype.ext (by simpa [k,h,diskGlueMap] using hq)⟩
  exact (hk.isClosedEmbedding hki).isEmbedding.toHomeomorphOfSurjective hks
#print axioms diskGlueHomeo
end ThomasYauGlue
