import EllipticTorusChordCoordinates
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def chordHalf (c : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) : Curve c :=
  if upper then liftPath c hc 1 t else conjugate c (liftPath c hc 1 t)

theorem chordHalf_cont (c : ℝ) (hc : 0≤c) (upper : Bool) : Continuous (chordHalf c hc upper) := by
  cases upper
  · exact (continuous_conjugate c).comp (liftPath c hc 1).continuous
  · exact (liftPath c hc 1).continuous

theorem chordHalf_proj (c : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) :
    (chordHalf c hc upper t).val.1=if upper then chordUp c t else chordDown c t := by
  cases upper
  · change starRingEnd ℂ ((liftPath c hc 1 t).val.1)=_
    rw [chord_lift_proj,conj_chord_up]
    rfl
  · exact chord_lift_proj c hc t

def chordTriangleInput (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool) (t : unitInterval) :
    branchTriangle c s := (triangleHomeo c s hc.1 hs) (simplexEdgeInput (if upper then 2 else 1) t)

theorem chordTriangleInput_cont (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool) :
    Continuous (chordTriangleInput c s hc hs upper) := by
  apply (triangleHomeo c s hc.1 hs).continuous.comp
  apply Continuous.subtype_mk
  cases upper
  · exact continuous_const.prodMk continuous_subtype_val
  · exact continuous_subtype_val.prodMk continuous_const

theorem chordTriangleInput_proj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool) (t : unitInterval) :
    (chordTriangleInput c s hc hs upper t).val=(scale c s (chordHalf c hc.1.le upper t)).val.1 := by
  change triangleParam c s (simplexEdgeInput (if upper then 2 else 1) t).val=(s:ℂ)^2*(chordHalf c hc.1.le upper t).val.1
  rw [chordHalf_proj]
  cases upper
  · exact lowerTriangle_projection c s t
  · exact upperTriangle_projection c s t

theorem chordHalf_zero_iff (c : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) :
    (chordHalf c hc upper t).val.2=0 ↔ t=0 ∨ t=1 := by
  have hQ : (chordHalf c hc upper t).val.2^2=Q c (chordHalf c hc upper t).val.1 := (chordHalf c hc upper t).property
  rw [chordHalf_proj] at hQ
  constructor
  · intro hz
    rw [hz,zero_pow (by decide : (2:ℕ)≠0)] at hQ
    by_contra hh
    have ht : (t:ℝ)∈Ioo (0:ℝ) 1 := ⟨lt_of_le_of_ne t.property.1 (by
      intro h; exact hh (Or.inl (Subtype.ext h.symm))),lt_of_le_of_ne t.property.2 (by
      intro h; exact hh (Or.inr (Subtype.ext h)))⟩
    rcases (Q_zero_iff c _).mp hQ.symm with h|h|h
    all_goals cases upper
    all_goals first
      | exact (lower_chord_no_branch_interior c t ht).1 h
      | exact (lower_chord_no_branch_interior c t ht).2.1 h
      | exact (lower_chord_no_branch_interior c t ht).2.2 h
      | exact (upper_chord_no_branch_interior c t ht).1 h
      | exact (upper_chord_no_branch_interior c t ht).2.1 h
      | exact (upper_chord_no_branch_interior c t ht).2.2 h
  · rintro (rfl|rfl)
    all_goals
      apply pow_eq_zero (n := 2)
      rw [hQ]
      cases upper <;> simp [chordUp,chordDown,Q,Complex.I_sq]

theorem actual_chordHalf_sheet (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool) :
    ∃ b : Bool, ∀ t : unitInterval,
      scale c s (chordHalf c hc.1.le upper t)=triangleSheet c s b (chordTriangleInput c s hc hs upper t) := by
  let f : unitInterval → ℂ := fun t => (scale c s (chordHalf c hc.1.le upper t)).val.2
  let g : unitInterval → ℂ := fun t => triangleRoot c s (chordTriangleInput c s hc hs upper t).val
  have hf : Continuous f := continuous_snd.comp (continuous_subtype_val.comp
    ((continuous_scale c s).comp (chordHalf_cont c hc.1.le upper)))
  have hg : Continuous g := (continuousOn_iff_continuous_restrict.mp (triangleRoot_cont c s hc.1)).comp
    (chordTriangleInput_cont c s hc hs upper)
  have hsq (t : unitInterval) : f t ^ 2=g t ^ 2 := by
    change (scale c s (chordHalf c hc.1.le upper t)).val.2^2=_
    rw [(scale c s (chordHalf c hc.1.le upper t)).property]
    change scaledQ c s (scale c s (chordHalf c hc.1.le upper t)).val.1=_
    change _=triangleRoot c s (chordTriangleInput c s hc hs upper t).val^2
    rw [triangleRoot_sq,chordTriangleInput_proj]
  let S := Ioo (0:unitInterval) 1
  have hgn : ∀ {t : unitInterval}, t∈S → g t≠0 := by
    intro t ht hz
    have hfz : f t=0 := by
      apply pow_eq_zero (n := 2)
      rw [hsq,hz,zero_pow (by decide : (2:ℕ)≠0)]
    change (s:ℂ)^3*(chordHalf c hc.1.le upper t).val.2=0 at hfz
    have hn : (s:ℂ)≠0 := by exact_mod_cast hs
    rcases (chordHalf_zero_iff c hc.1.le upper t).mp ((mul_eq_zero.mp hfz).resolve_left (pow_ne_zero 3 hn)) with h|h
    · exact (lt_irrefl _ (h ▸ ht.1))
    · exact (lt_irrefl _ (h ▸ ht.2))
  have hS : IsPreconnected S := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have hi : ((↑) : unitInterval→ℝ) '' S = Ioo (0:ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨ht.1,ht.2⟩
      · intro hx
        exact ⟨⟨x, hx.1.le, hx.2.le⟩,⟨hx.1,hx.2⟩,rfl⟩
    rw [hi]
    exact isPreconnected_Ioo
  have hep (t : unitInterval) (ht : t=0 ∨ t=1) : f t=0 ∧ g t=0 := by
    have hfz : f t=0 := by
      change (s:ℂ)^3*(chordHalf c hc.1.le upper t).val.2=0
      rw [(chordHalf_zero_iff c hc.1.le upper t).mpr ht,mul_zero]
    refine ⟨hfz,?_⟩
    apply pow_eq_zero (n := 2)
    rw [←hsq,hfz,zero_pow (by decide : (2:ℕ)≠0)]
  have he := hS.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn (fun t _ => hsq t) hgn
  rcases he with h|h
  · refine ⟨true,fun t=>?_⟩
    apply Subtype.ext; apply Prod.ext
    · exact (chordTriangleInput_proj c s hc hs upper t).symm
    · change f t=g t
      by_cases ht : t∈S
      · exact h ht
      · have hh : t=0 ∨ t=1 := by
          by_cases h0 : t=0
          · exact Or.inl h0
          by_cases h1 : t=1
          · exact Or.inr h1
          exact False.elim (ht ⟨lt_of_le_of_ne t.property.1 (by intro e; exact h0 e.symm),
            lt_of_le_of_ne t.property.2 (by intro e; exact h1 e)⟩)
        rw [(hep t hh).1,(hep t hh).2]
  · refine ⟨false,fun t=>?_⟩
    apply Subtype.ext; apply Prod.ext
    · exact (chordTriangleInput_proj c s hc hs upper t).symm
    · change f t= -g t
      by_cases ht : t∈S
      · exact h ht
      · have hh : t=0 ∨ t=1 := by
          by_cases h0 : t=0
          · exact Or.inl h0
          by_cases h1 : t=1
          · exact Or.inr h1
          exact False.elim (ht ⟨lt_of_le_of_ne t.property.1 (by intro e; exact h0 e.symm),
            lt_of_le_of_ne t.property.2 (by intro e; exact h1 e)⟩)
        rw [(hep t hh).1,(hep t hh).2,neg_zero]

#print axioms actual_chordHalf_sheet
end ThomasYauInner
