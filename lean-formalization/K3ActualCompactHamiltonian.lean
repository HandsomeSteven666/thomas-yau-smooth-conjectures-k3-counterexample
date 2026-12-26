import K3JointGlobalExtension
import K3TorusActualFamily
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive

-- This invokes the actual Darboux homeomorphism and the actual annular
-- embedding, not a hypothetical smooth replacement family.
theorem actual_K3_compact_Hamiltonian_on_parameter_intervals (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (r R a b δ : ℝ),
      ActualRealExact c G ∧ e.source⊆cuspPlaneOpen ∧ (e:P→P)=weightedMap q ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<R^2 ∧ 0<δ ∧
      (∀ p∈e.source, ∀ v w : P, wedge (weightedMapD q p v) (weightedMapD q p w)=residueCoeff k p*wedge v w) ∧
      ∀ l u : ℝ, 0<l → l≤u → u<δ →
        ∃ H : ℝ × P→ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧
          tsupport H⊆Prod.snd ⁻¹' e.target ∧
          ∀ p∈jointReplacement c r R a b l u hc.1 G,
            H p=replacementPrescription c r R a b l u hc.1 G p := by
  obtain ⟨c,hc,G,hG⟩ := actual_real_period_exact
  obtain ⟨q,e,hs0,ht0,hmap,he,hd⟩ := actual_darboux_homeo k hk
  obtain ⟨r,R,a,b,δ,hr,hrR,hra,hab,hbR,hδ,h⟩ := exists_small_replacement e ht0 c hc
  let ε := min δ (r/2)
  have hε : 0<ε := lt_min hδ (by positivity)
  refine ⟨c,hc,G,q,e,r,R,a,b,ε,hG,he,hmap,hr,hrR,hra,hab,hbR,hε,
    fun p hp=>(hd p hp).2.2,?_⟩
  intro l u hl hlu hu
  have htime : ∀ s∈Icc l u, s∈Ioo (0:ℝ) δ :=
    fun s hs=>⟨hl.trans_le hs.1,hs.2.trans_lt (hu.trans_le (min_le_left _ _))⟩
  have hss : ∀ s∈Icc l u, s^2≤r^2/4 := by
    intro s hs
    have hlt := hs.2.trans_lt (hu.trans_le (min_le_right _ _))
    have hpos := hl.trans_le hs.1
    nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hlt.le)]
  have hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s :=
    fun s hs=>(h s (htime s hs) hG).2.2.1
  have hEmb : ∀ s (hs : s∈Icc l u), Function.Injective
      (fun w : fixedAnnulus r R=>normalizedGraph c s r R a b hc.1 (hl.trans_le hs.1).ne' G w.val) :=
    fun s hs=>(h s (htime s hs) hG).2.2.2.injective
  have hKU : jointReplacement c r R a b l u hc.1 G⊆Prod.snd ⁻¹' e.target := by
    intro p hp
    rcases hp with hi|hg
    · exact (h p.1 (htime p.1 hi.1) hG).1 (Or.inl hi.2)
    · obtain ⟨z,hz,rfl⟩ := hg
      have heq := jointNormalizedGraph_value c r R a b hc.1 G z.1 (htime z.1 hz.1).1.ne' z.2
      rw [heq]
      exact (h z.1 (htime z.1 hz.1) hG).1 (Or.inr ⟨z.2,hz.2,rfl⟩)
  exact actual_jointReplacement_compact_Hamiltonian c r R a b l u hc hG hl hr hrR.le hra hab hss hsub hEmb
    _ (e.open_target.preimage continuous_snd) hKU

#print axioms actual_K3_compact_Hamiltonian_on_parameter_intervals
end ThomasYauPrimitive
