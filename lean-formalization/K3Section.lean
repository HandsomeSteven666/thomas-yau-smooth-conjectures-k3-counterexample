import K3ProjectionBase
noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauProjection
namespace ThomasYauSection
def sectRep : AllCharts → AllCharts
  | Sum.inl p => Sum.inl (sectionRep false p.val.1 p.property.1)
  | Sum.inr p => Sum.inr (sectionRep true p.val.1 p.property.1)
def qsect (p : AllCharts) : Model := Quot.mk glue (sectRep p)
theorem qsect_cont : Continuous qsect := by
  apply continuous_quot_mk.comp
  apply continuous_sum_dom.mpr
  constructor
  · apply continuous_inl.comp
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val |>.prodMk continuous_const
  · apply continuous_inr.comp
    apply Continuous.subtype_mk
    exact continuous_fst.comp continuous_subtype_val |>.prodMk continuous_const
theorem baseRep_surj : Function.Surjective baseRep := by
  intro z
  obtain ⟨m, hm⟩ := projection_surj z
  obtain ⟨p, rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  exact ⟨p,hm⟩
theorem qsect_fiber {p q : AllCharts} (h : baseRep p = baseRep q) : qsect p=qsect q := by
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      have he : p.val.1 = q.val.1 := by simpa [baseRep] using h
      apply Quot.sound
      left
      exact ⟨rfl,he,1,by simp,by simp [sectRep,sectionRep,fiber,scale]⟩
    | inr q =>
      have hz : q.val.1≠0 := by
        intro hz
        simp [baseRep,invBase,hz] at h
      have he : p.val.1=q.val.1⁻¹ := by simpa [baseRep,invBase,hz] using h
      have hnorm : ‖q.val.1‖=1 := by
        have hp := p.property.1
        rw [he,norm_inv] at hp
        exact le_antisymm q.property.1 ((inv_le_one₀ (norm_pos_iff.mpr hz)).mp hp)
      have hn : ‖p.val.1‖=1 := by rw [he,norm_inv,hnorm,inv_one]
      apply Quot.sound
      right
      refine ⟨rfl,rfl,hn,by simp [sectRep,base,sectionRep,he],?_⟩
      refine ⟨p.val.1^6,by simp [norm_pow,hn],?_⟩
      simp [sectRep,sectionRep,fiber,ThomasYauCompact.trans,scale,base]
      symm
      apply div_self
      apply pow_ne_zero
      intro h0
      rw [h0,norm_zero] at hn
      norm_num at hn
  | inr p =>
    cases q with
    | inl q =>
      symm
      -- reverse the mixed case
      have hz : p.val.1≠0 := by
        intro hz
        simp [baseRep,invBase,hz] at h
      have he : q.val.1=p.val.1⁻¹ := by simpa [baseRep,invBase,hz] using h.symm
      have hnorm : ‖p.val.1‖=1 := by
        have hp := q.property.1
        rw [he,norm_inv] at hp
        exact le_antisymm p.property.1 ((inv_le_one₀ (norm_pos_iff.mpr hz)).mp hp)
      have hn : ‖q.val.1‖=1 := by rw [he,norm_inv,hnorm,inv_one]
      apply Quot.sound
      right
      refine ⟨rfl,rfl,hn,by simp [sectRep,base,sectionRep,he],?_⟩
      refine ⟨q.val.1^6,by simp [norm_pow,hn],?_⟩
      simp [sectRep,sectionRep,fiber,ThomasYauCompact.trans,scale,base]
      symm
      apply div_self
      apply pow_ne_zero
      intro h0
      rw [h0,norm_zero] at hn
      norm_num at hn
    | inr q =>
      have h1 : baseSwitch (p.val.1 : OnePoint ℂ)=baseSwitch (q.val.1 : OnePoint ℂ) := h
      have hpq : p.val.1=q.val.1 := by
        have hh := congrArg baseSwitch h1
        rw [baseSwitch_involutive,baseSwitch_involutive] at hh
        simpa using hh
      apply Quot.sound
      left
      exact ⟨rfl,hpq,1,by simp,by simp [sectRep,sectionRep,fiber,scale]⟩
def sectionMap (z : OnePoint ℂ) : Model := qsect (Classical.choose (baseRep_surj z))
theorem sectionMap_rep (p : AllCharts) : sectionMap (baseRep p)=qsect p :=
  qsect_fiber (Classical.choose_spec (baseRep_surj (baseRep p)))
theorem sectionMap_cont : Continuous sectionMap := by
  apply (IsQuotientMap.of_surjective_continuous baseRep_surj baseRep_cont).continuous_iff.mpr
  convert qsect_cont using 1
  ext p
  exact sectionMap_rep p
theorem sectionMap_rightInverse : Function.RightInverse sectionMap projection := by
  intro z
  obtain ⟨p,rfl⟩ := baseRep_surj z
  rw [sectionMap_rep]
  cases p <;> rfl
theorem sectionMap_injective : Function.Injective sectionMap := sectionMap_rightInverse.injective
theorem section_fibre_unique (z : OnePoint ℂ) :
    Set.range sectionMap ∩ projection ⁻¹' {z} = {sectionMap z} := by
  ext m
  constructor
  · rintro ⟨⟨t,rfl⟩,h⟩
    simp only [mem_preimage,mem_singleton_iff,sectionMap_rightInverse t] at h
    simp [h]
  · intro h
    have he : m=sectionMap z := h
    subst m
    exact ⟨⟨z,rfl⟩,sectionMap_rightInverse z⟩
#print axioms sectionMap_cont
#print axioms sectionMap_rightInverse
#print axioms section_fibre_unique
end ThomasYauSection
