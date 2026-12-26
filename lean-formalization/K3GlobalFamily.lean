import K3GlobalReplacement
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauPrimitive ThomasYauCuspFiber ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem actual_global_replacement_family (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P)
      (he : e.source⊆cuspPlaneOpen) (h0 : (0:P)∈e.target)
      (r R a b δ : ℝ), ActualRealExact c G ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<R^2 ∧ 0<δ ∧
      (e:P→P)=weightedMap q ∧
      (∀ p∈e.source, ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v) ∧
      (∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) δ),
        IsCompact (globalReplacement e he c s r R a b hc.1 hs.1.ne' G) ∧
        (globalReplacement e he c s r R a b hc.1 hs.1.ne' G).Nonempty ∧
        actualDarbouxEmbed e he ⟨0,h0⟩∉globalReplacement e he c s r R a b hc.1 hs.1.ne' G ∧
        (∀ z : e.target, actualDarbouxEmbed e he z∈globalReplacement e he c s r R a b hc.1 hs.1.ne' G ↔
          z.val∈patchedLocal c s r R a b hc.1 hs.1.ne' G) ∧
        (∀ m : Model, m∉Set.range (actualDarbouxEmbed e he) →
          (m∈globalReplacement e he c s r R a b hc.1 hs.1.ne' G ↔ m∈actualCuspFiber 1))) := by
  obtain ⟨c,hc,G,hG⟩ := actual_real_period_exact
  obtain ⟨q,e,hs0,ht0,hmap,he,hd⟩ := actual_darboux_homeo k hk
  obtain ⟨r,R,a,b,δ₀,hr,hrR,hra,hab,hbR,hδ0,hpatch⟩ := exists_small_replacement e ht0 c hc
  let δ := min δ₀ (r/2)
  have hδ : 0<δ := lt_min hδ0 (by positivity)
  refine ⟨c,hc,G,q,e,he,ht0,r,R,a,b,δ,hG,hr,hrR,hra,hab,hbR,hδ,hmap,fun p hp => (hd p hp).2.2,?_⟩
  intro s hs
  have hs0 : s∈Ioo (0:ℝ) δ₀ := ⟨hs.1,hs.2.trans_le (min_le_left _ _)⟩
  have hs1 : s<r/2 := hs.2.trans_le (min_le_right _ _)
  have hss : s^2≤r^2/4 := by nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr hs1.le)]
  obtain ⟨hsub,hK,hann,hgraph⟩ := hpatch s hs0 hG
  have hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0 := fun p hp => (hd p hp).2.1
  have hchart := globalReplacement_chart e he hdef c s r R a b hc.1 hs.1.ne' G
  refine ⟨globalReplacement_compact e he c s r R a b hc.1 hs.1.ne' G hK hsub,?_ ,?_ ,hchart,
    fun m hm => globalReplacement_outside e he c s r R a b hc.1 hs.1.ne' G hm⟩
  · let p : P := (-(c:ℂ)*(s:ℂ)^2,0)
    have hp : p∈innerPiece c s r := by
      refine ⟨?_,?_⟩
      · change ‖-(c:ℂ)*(s:ℂ)^2‖≤r^2
        rw [norm_mul,norm_neg,Complex.norm_real,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1.le,Real.norm_eq_abs,sq_abs]
        nlinarith [mul_nonneg (sub_nonneg.mpr hc.2.le) (sq_nonneg s)]
      · dsimp [p]; ring
    have hp' : p∈replacementSet c s r R a b hc.1 hs.1.ne' G := Or.inl hp
    let z : e.target := ⟨p,hsub hp'⟩
    exact ⟨actualDarbouxEmbed e he z,Or.inl ((chartImage_membership e he _ z).mpr hp')⟩
  · intro h
    have hm := (hchart ⟨0,ht0⟩).mp h
    have ha0 : ‖(0:ℂ)‖<a := by rw [norm_zero]; exact (sq_nonneg r).trans_lt hra
    have hzero := (patch_inner_eq c s r R a b hc.1 hs.1.ne' hG hab hr.le (hr.le.trans hrR.le) hbR hann 0 0 ha0).mp hm
    simp only [zero_pow (by norm_num : 2≠0),zero_add] at hzero
    exact (mul_ne_zero (mul_ne_zero (by exact_mod_cast hc.1.ne') (pow_ne_zero _ (by exact_mod_cast hs.1.ne'))) (pow_ne_zero _ (by exact_mod_cast hs.1.ne'))) hzero.symm

#print axioms actual_global_replacement_family
end ThomasYauCuspChart
