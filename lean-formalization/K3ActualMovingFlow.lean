import K3ActualGlobalFamilyInvariance
import K3ActualCompactHamiltonian
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive

theorem jointReplacement_fiber (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (s : ℝ) (hs : s∈Icc l u) (hs0 : s≠0) (p : P) :
    (s,p)∈jointReplacement c r R a b l u hc G ↔ p∈replacementSet c s r R a b hc hs0 G := by
  constructor
  · rintro (hi|hg)
    · exact Or.inl hi.2
    · obtain ⟨z,hz,he⟩ := hg
      have he' := (jointNormalizedGraph_value c r R a b hc G z.1 (by
        have ht : z.1=s := congrArg Prod.fst he
        exact ht.symm ▸ hs0) z.2).symm.trans he
      have ht : z.1=s := congrArg Prod.fst he'
      have he'' : normalizedGraph c z.1 r R a b hc (by rw [ht]; exact hs0) G z.2=p :=
        congrArg Prod.snd he'
      have h : jointCutoffGraph c r R a b hc G (z.1,z.2)=p :=
        (jointCutoffGraph_value c r R a b hc G z.1 (by rw [ht]; exact hs0) z.2).trans he''
      rw [ht,jointCutoffGraph_value c r R a b hc G s hs0 z.2] at h
      exact Or.inr ⟨z.2,hz.2,h⟩
  · rintro (hi|hg)
    · exact Or.inl ⟨hs,hi⟩
    · obtain ⟨w,hw,rfl⟩ := hg
      exact Or.inr ⟨(s,w),⟨hs,hw⟩,jointNormalizedGraph_value c r R a b hc G s hs0 w⟩

theorem actual_K3_moving_replacement_ambient_flow (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (r R a b B δ : ℝ),
      ActualRealExact c G ∧ e.source⊆cuspPlaneOpen ∧ (e:P→P)=weightedMap q ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<B ∧ B<R^2 ∧ 0<δ ∧
      (∀ p∈e.source, ∀ v w : P, wedge (weightedMapD q p v) (weightedMapD q p w)=residueCoeff k p*wedge v w) ∧
      ∀ (l u : ℝ) (hl : 0<l), l≤u → u<δ →
        ∃ (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H),
          (∀ (t : ℝ) (ht : t∈Ioo l u), replacementSet c t r R a b hc.1 (hl.trans ht.1).ne' G⊆e.target) ∧
          tsupport H⊆Prod.snd ⁻¹' e.target ∧
          (∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0) ∧
          (∀ p∈jointReplacement c r R a b l u hc.1 G,
            H p=replacementPrescription c r R a b l u hc.1 G p) ∧
          ∀ (t s : ℝ) (ht : t∈Ioo l u) (hs : s∈Ioo l u),
            (globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
              (spatialHamiltonianField_compact H hK) t s) '' replacementSet c t r R a b hc.1 (hl.trans ht.1).ne' G =
            replacementSet c s r R a b hc.1 (hl.trans hs.1).ne' G := by
  obtain ⟨c,hc,G,hG⟩ := actual_real_period_exact
  obtain ⟨q,e,hs0,ht0,hmap,he,hd⟩ := actual_darboux_homeo k hk
  obtain ⟨r,R,a,b,δ,hr,hrR,hra,hab,hbR,hδ,h⟩ := exists_small_replacement e ht0 c hc
  let ε := min δ (r/2)
  have hε : 0<ε := lt_min hδ (by positivity)
  let B := (b+R^2)/2
  have hbB : b<B := by dsimp [B]; linarith
  have hBR : B<R^2 := by dsimp [B]; linarith
  refine ⟨c,hc,G,q,e,r,R,a,b,B,ε,hG,he,hmap,hr,hrR,hra,hab,hbB,hBR,hε,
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
  have himb := jointAnnularEmbedding c r R a b l u hc.1 hG hl hr hrR.le hsub hEmb
  have hInj : InjOn (jointNormalizedGraph c r R a b hc.1 G) (Icc l u ×ˢ fixedAnnulus r R) := by
    intro x hx y hy he
    have hf : (⟨x,hx⟩ : Icc l u ×ˢ fixedAnnulus r R)=⟨y,hy⟩ := himb.injective he
    exact congrArg Subtype.val hf
  have hKU : jointReplacement c r R a b l u hc.1 G⊆Prod.snd ⁻¹' e.target := by
    intro p hp
    rcases hp with hi|hg
    · exact (h p.1 (htime p.1 hi.1) hG).1 (Or.inl hi.2)
    · obtain ⟨z,hz,rfl⟩ := hg
      have heq := jointNormalizedGraph_value c r R a b hc.1 G z.1 (htime z.1 hz.1).1.ne' z.2
      rw [heq]
      exact (h z.1 (htime z.1 hz.1) hG).1 (Or.inr ⟨z.2,hz.2,rfl⟩)
  obtain ⟨H,hH,hK,hHs,hpres⟩ := actual_jointReplacement_compact_Hamiltonian c r R a b l u hc hG hl hr hrR.le hra hab hss hsub hEmb _ (e.open_target.preimage continuous_snd) hKU
  let J := stationaryHamiltonian H b B
  have hJ := stationaryHamiltonian_smooth H hH b B
  have hJK := stationaryHamiltonian_compact H hK b B
  have hb0 : 0≤b := (sq_nonneg r).trans (hra.trans hab).le
  have hjs := (stationaryHamiltonian_support H b B).trans hHs
  have hstatic (s : ℝ) (x : P) (hx : B<‖x.1‖) : spatialHamiltonianField J (s,x)=0 :=
    stationaryHamiltonian_field_zero H b B hb0 hbB (s,x) hx
  have hjpres : ∀ p∈jointReplacement c r R a b l u hc.1 G, J p=replacementPrescription c r R a b l u hc.1 G p :=
    stationaryHamiltonian_preserves c r R a b l u hc.1 hG hl hra hab hsub hInj H hpres B hbB
  refine ⟨J,hJ,hJK,fun t ht=>(h t (htime t (Ioo_subset_Icc_self ht)) hG).1,hjs,hstatic,hjpres,?_⟩
  intro t s ht hs
  have heq := actualFamilyFlow_bijection c r R a b l u B hc hG hl hr hrR.le hra hab hbB hBR hss hsub hInj
    J hJ hJK hjpres hstatic t s ht hs
  have ht' : {x : P | (t,x)∈jointReplacement c r R a b l u hc.1 G}=
      replacementSet c t r R a b hc.1 (hl.trans ht.1).ne' G := by
    ext x; exact jointReplacement_fiber c r R a b l u hc.1 G t (Ioo_subset_Icc_self ht) _ x
  have hs' : {x : P | (s,x)∈jointReplacement c r R a b l u hc.1 G}=
      replacementSet c s r R a b hc.1 (hl.trans hs.1).ne' G := by
    ext x; exact jointReplacement_fiber c r R a b l u hc.1 G s (Ioo_subset_Icc_self hs) _ x
  rw [ht',hs'] at heq
  exact heq

#print axioms actual_K3_moving_replacement_ambient_flow
end ThomasYauPrimitive
