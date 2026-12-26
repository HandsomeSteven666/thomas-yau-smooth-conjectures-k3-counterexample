import EllipticOrientedChordChart
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem oriented_upper_half_w (c s : ℝ) (hc : 0≤c) (hs : s≠0) (t : unitInterval) (ht : (t:ℝ)<1) :
    chordLocalW c s hc true t=(Real.sqrt t.val:ℂ)*orientedChordDirection c s hc := by
  let f : unitInterval → ℂ := chordLocalW c s hc true
  let g : unitInterval → ℂ := fun x => (Real.sqrt x.val:ℂ)*orientedChordDirection c s hc
  let S := Ioo (0:unitInterval) 1
  have hf : ContinuousOn f S := (chordLocalW_contOn c s hc hs true).mono (fun x hx => hx.2)
  have hg : Continuous g := by
    unfold g
    exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)).mul continuous_const
  have he (x : unitInterval) (hx : (x:ℝ)<1) : f x ^ 2=g x ^ 2 := by
    change chordLocalW c s hc true x ^ 2=((Real.sqrt x.val:ℂ)*orientedChordDirection c s hc)^2
    rw [chordLocalW_sq c s hc hs _ x hx,mul_pow,orientedChordDirection_sq c s hc hs]
    have hsq : (Real.sqrt x.val:ℂ)^2=(x.val:ℂ) := by
      rw [←Complex.ofReal_pow,Real.sq_sqrt x.property.1]
    rw [hsq]
    rfl
  have hnA : orientedChordDirection c s hc≠0 := by
    intro h
    have hd := orientedChordDirection_negative c s hc hs
    rw [h] at hd
    simp [orientedChordDet] at hd
    exact hs (by nlinarith [sq_nonneg s])
  have hgn : ∀ {x : unitInterval}, x∈S → g x≠0 := by
    intro x hx
    have hpos : 0<(x:ℝ) := hx.1
    exact mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne') hnA
  have hS : IsPreconnected S := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have hi : ((↑) : unitInterval→ℝ) '' S=Ioo (0:ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨u,hu,rfl⟩
        exact ⟨hu.1,hu.2⟩
      · intro hx
        exact ⟨⟨x,hx.1.le,hx.2.le⟩,⟨hx.1,hx.2⟩,rfl⟩
    rw [hi]
    exact isPreconnected_Ioo
  let m : unitInterval := ⟨1/2,by norm_num,by norm_num⟩
  have hm : m∈S := by
    change (0:ℝ)<1/2 ∧ (1/2:ℝ)<1
    norm_num
  have hfm : f m=g m := by
    change chordLocalW c s hc true m=(Real.sqrt (1/2:ℝ):ℂ)*(chordLocalW c s hc true m / (Real.sqrt (1/2:ℝ):ℂ))
    have hn : (Real.sqrt (1/2:ℝ):ℂ)≠0 := by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<1/2)).ne'
    field_simp [hn]
  have hall : EqOn f g S := by
    rcases hS.eq_or_eq_neg_of_sq_eq hf hg.continuousOn (fun x hx => he x hx.2) hgn with h|h
    · exact h
    · have hbad := h hm
      change f m= -g m at hbad
      rw [hfm] at hbad
      have hz : (2:ℂ)*g m=0 := by linear_combination hbad
      exact False.elim ((hgn hm) ((mul_eq_zero.mp hz).resolve_left (by norm_num)))
  by_cases h0 : t=0
  · subst t
    have hz := chordLocalW_sq c s hc hs true (0:unitInterval) (by norm_num)
    norm_num at hz
    simpa using hz
  · exact hall ⟨lt_of_le_of_ne t.property.1 (by intro h; exact h0 h.symm),ht⟩

def orientedDirectionFor (c s : ℝ) (hc : 0≤c) (upper : Bool) : ℂ :=
  if upper then orientedChordDirection c s hc else starRingEnd ℂ (orientedChordDirection c s hc)

theorem oriented_both_half_w (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool) (t : unitInterval)
    (ht : (t:ℝ)<1) :
    chordLocalW c s hc upper t=(Real.sqrt t.val:ℂ)*orientedDirectionFor c s hc upper := by
  cases upper
  · rw [chordLocalW_conj c s hc hs t ht,oriented_upper_half_w c s hc hs t ht]
    simp [orientedDirectionFor]
  · exact oriented_upper_half_w c s hc hs t ht

theorem orientedDirectionFor_sq (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool) :
    orientedDirectionFor c s hc upper^2=(s:ℂ)^2*((c:ℂ)+(if upper then Complex.I else -Complex.I)) := by
  cases upper
  · change (starRingEnd ℂ (orientedChordDirection c s hc))^2=_
    rw [←map_pow,orientedChordDirection_sq c s hc hs]
    simp
  · exact orientedChordDirection_sq c s hc hs

def branchArcParam (r : ℝ) (hr : r∈Ioo (-1:ℝ) 1) : unitInterval :=
  ⟨r^2,sq_nonneg _,by nlinarith [mul_pos (show 0<1-r by linarith [hr.2]) (show 0<1+r by linarith [hr.1])]⟩

def localOrientedTime (r : ℝ) (hr : r∈Ioo (-1:ℝ) 1) : unitInterval :=
  ⟨if 0≤r then r^2/2 else 1-r^2/2,by
      have hsq := (branchArcParam r hr).property
      change 0≤r^2 ∧ r^2≤1 at hsq
      split <;> linarith [hsq.1,hsq.2],
    by
      have hsq := (branchArcParam r hr).property
      change 0≤r^2 ∧ r^2≤1 at hsq
      split <;> linarith [hsq.1,hsq.2]⟩

def actualChordScaledPoint (c s : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) : Scaled c s :=
  scale c s (if upper then upperChordLoop c hc t else lowerChordLoop c hc t)

theorem actualChordScaled_coe (c s : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) :
    (actualChordScaledPoint c s hc upper t : OnePoint (Scaled c s)) =
      (if upper then compactUpperChord c s hc else compactLowerChord c s hc) t := by
  cases upper <;> rfl

theorem flipped_chordW (c s : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) :
    let p := scale c s (flip c (chordHalf c hc upper t))
    p.val.2/commonScaledG s p.val.1= -chordLocalW c s hc upper t := by
  simp [scale,ThomasYauClosedPaths.flip,chordLocalW,mul_neg,neg_div]

theorem actual_oriented_chord_local (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool)
    (r : ℝ) (hr : r∈Ioo (-1:ℝ) 1) :
    let p := actualChordScaledPoint c s hc upper (localOrientedTime r hr)
    p.val.1∈commonScaledU s ∧ (commonScaledChart c s).coord p.val=(r:ℂ)*orientedDirectionFor c s hc upper := by
  let t := localOrientedTime r hr
  let q := branchArcParam r hr
  have hq : (q:ℝ)<1 := by
    change r^2<1
    nlinarith [mul_pos (show 0<1-r by linarith [hr.2]) (show 0<1+r by linarith [hr.1])]
  have hq' : r^2<1 := hq
  have hm := chordInput_common_mem c s hc hs upper q hq
  have hw := oriented_both_half_w c s hc hs upper q hq
  by_cases h : 0≤r
  · have ht : (t:ℝ)≤1/2 := by
      change (if 0≤r then r^2/2 else 1-r^2/2)≤1/2
      rw [if_pos h]; linarith [hq']
    have hp : chordTwoParam t ht=q := by
      apply Subtype.ext
      change 2*(if 0≤r then r^2/2 else 1-r^2/2)=r^2
      rw [if_pos h]; ring
    have he := compactChord_forward c s hc upper t ht
    rw [←actualChordScaled_coe,hp] at he
    have he' := OnePoint.coe_injective he
    change (actualChordScaledPoint c s hc upper t).val.1∈commonScaledU s ∧
      (commonScaledChart c s).coord (actualChordScaledPoint c s hc upper t).val=_
    rw [he']
    refine ⟨hm,?_⟩
    change chordLocalW c s hc upper q=_
    rw [hw]
    change (Real.sqrt (r^2):ℂ)*_=_
    rw [Real.sqrt_sq h]
  · have ht : ¬(t:ℝ)≤1/2 := by
      change ¬(if 0≤r then r^2/2 else 1-r^2/2)≤1/2
      rw [if_neg h]; linarith [hq']
    have hp : chordBackParam t ht=q := by
      apply Subtype.ext
      change 2-2*(if 0≤r then r^2/2 else 1-r^2/2)=r^2
      rw [if_neg h]; ring
    have he := compactChord_backward c s hc upper t ht
    rw [←actualChordScaled_coe,hp] at he
    have he' := OnePoint.coe_injective he
    change (actualChordScaledPoint c s hc upper t).val.1∈commonScaledU s ∧
      (commonScaledChart c s).coord (actualChordScaledPoint c s hc upper t).val=_
    rw [he']
    refine ⟨hm,?_⟩
    change _ = _
    rw [show (commonScaledChart c s).coord (scale c s (flip c (chordHalf c hc upper q))).val= -chordLocalW c s hc upper q from flipped_chordW c s hc upper q,hw]
    change -((Real.sqrt (r^2):ℂ)*_)=_
    rw [Real.sqrt_sq_eq_abs,abs_of_nonpos (le_of_not_ge h)]
    push_cast
    ring

#print axioms oriented_upper_half_w
#print axioms actual_oriented_chord_local
end ThomasYauInner
