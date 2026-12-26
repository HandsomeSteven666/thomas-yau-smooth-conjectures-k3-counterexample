import Mathlib.Topology.Piecewise
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Homeomorph.Lemmas
noncomputable section
open Set Topology Classical
namespace ThomasYauGlue
variable {X : Type*} [TopologicalSpace X] [T2Space X]
variable (A B C : Set X) (e : B ≃ₜ C)

def gluedMap (p : (A ∪ B : Set X)) : (A ∪ C : Set X) :=
  if hp : p.val∈A then ⟨p.val,Or.inl hp⟩
  else ⟨(e ⟨p.val,p.property.resolve_left hp⟩).val,Or.inr (e ⟨p.val,p.property.resolve_left hp⟩).property⟩

theorem gluedMap_on_A (p : (A ∪ B : Set X)) (hp : p.val∈A) : (gluedMap A B C e p).val=p.val := by
  simp [gluedMap,hp]

theorem gluedMap_on_B (hfix : ∀ p : B, p.val∈A → (e p).val=p.val)
    (p : (A ∪ B : Set X)) (hp : p.val∈B) : (gluedMap A B C e p).val=(e ⟨p.val,hp⟩).val := by
  by_cases h : p.val∈A
  · rw [gluedMap_on_A A B C e p h]
    exact (hfix ⟨p.val,hp⟩ h).symm
  · simp [gluedMap,h]

theorem gluedMap_cont (hA : IsClosed A) (hB : IsClosed B)
    (hfix : ∀ p : B, p.val∈A → (e p).val=p.val) :
    Continuous (gluedMap A B C e) := by
  have hAs : IsClosed (Subtype.val ⁻¹' A : Set (↑(A∪B : Set X))) := hA.preimage continuous_subtype_val
  have hBs : IsClosed (Subtype.val ⁻¹' B : Set (↑(A∪B : Set X))) := hB.preimage continuous_subtype_val
  have hca : ContinuousOn (fun p : (A∪B : Set X) => (gluedMap A B C e p).val) (Subtype.val ⁻¹' A) :=
    continuous_subtype_val.continuousOn.congr (fun p hp => gluedMap_on_A A B C e p hp)
  have hcb : ContinuousOn (fun p : (A∪B : Set X) => (gluedMap A B C e p).val) (Subtype.val ⁻¹' B) := by
    apply continuousOn_iff_continuous_restrict.mpr
    let f : (Subtype.val ⁻¹' B : Set (↑(A∪B : Set X)))→B := fun p => ⟨p.val.val,p.property⟩
    have hf : Continuous f := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    have hc := continuous_subtype_val.comp (e.continuous.comp hf)
    have heq : (fun p : (Subtype.val ⁻¹' B : Set (↑(A∪B : Set X))) => (gluedMap A B C e p.val).val)=
        fun p => (e (f p)).val := funext (fun p => gluedMap_on_B A B C e hfix p.val p.property)
    change Continuous (fun p : (Subtype.val ⁻¹' B : Set (↑(A∪B : Set X))) => (gluedMap A B C e p.val).val)
    rw [heq]
    exact hc
  have hU : (Subtype.val ⁻¹' A : Set (↑(A∪B : Set X))) ∪ (Subtype.val ⁻¹' B : Set (↑(A∪B : Set X)))=univ := by
    ext p
    exact iff_true_intro p.property
  have h := hca.union_isClosed hAs hBs hcb
  rw [hU,← continuous_iff_continuousOn_univ] at h
  exact h.subtype_mk _

theorem gluedMap_bij (hfix : ∀ p : B, p.val∈A → (e p).val=p.val)
    (hpres : ∀ p : B, (e p).val∈A ↔ p.val∈A) :
    Function.Bijective (gluedMap A B C e) := by
  constructor
  · intro p q h
    have hv := congrArg Subtype.val h
    by_cases hp : p.val∈A <;> by_cases hq : q.val∈A
    · apply Subtype.ext
      simpa [gluedMap,hp,hq] using hv
    · have hqb := q.property.resolve_left hq
      rw [gluedMap_on_A A B C e p hp,gluedMap_on_B A B C e hfix q hqb] at hv
      exact False.elim (hq ((hpres ⟨q.val,hqb⟩).mp (hv ▸ hp)))
    · have hpb := p.property.resolve_left hp
      rw [gluedMap_on_B A B C e hfix p hpb,gluedMap_on_A A B C e q hq] at hv
      exact False.elim (hp ((hpres ⟨p.val,hpb⟩).mp (hv.symm ▸ hq)))
    · have hpb := p.property.resolve_left hp
      have hqb := q.property.resolve_left hq
      rw [gluedMap_on_B A B C e hfix p hpb,gluedMap_on_B A B C e hfix q hqb] at hv
      exact Subtype.ext (congrArg (fun z:B=>z.val) (e.injective (Subtype.ext hv)))
  · intro q
    by_cases hq : q.val∈A
    · exact ⟨⟨q.val,Or.inl hq⟩,Subtype.ext (gluedMap_on_A A B C e _ hq)⟩
    · let y : C := ⟨q.val,q.property.resolve_left hq⟩
      let p : B := e.symm y
      refine ⟨⟨p.val,Or.inr p.property⟩,Subtype.ext ?_⟩
      rw [gluedMap_on_B A B C e hfix _ p.property]
      change (e (e.symm y)).val=q.val
      rw [e.apply_symm_apply]

def gluedHomeo (hA : IsCompact A) (hB : IsCompact B)
    (hfix : ∀ p : B, p.val∈A → (e p).val=p.val)
    (hpres : ∀ p : B, (e p).val∈A ↔ p.val∈A) :
    (A∪B : Set X) ≃ₜ (A∪C : Set X) := by
  haveI : CompactSpace (A∪B : Set X) := isCompact_iff_compactSpace.mp (hA.union hB)
  have h := gluedMap_bij A B C e hfix hpres
  exact ((gluedMap_cont A B C e hA.isClosed hB.isClosed hfix).isClosedEmbedding h.1).isEmbedding.toHomeomorphOfSurjective h.2

#print axioms gluedHomeo
end ThomasYauGlue
