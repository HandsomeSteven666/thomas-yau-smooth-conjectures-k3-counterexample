import K3JointReplacementCompact
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem jointNormalizedGraph_value (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (s : ℝ) (hs : s≠0) (w : ℂ) :
    jointNormalizedGraph c r R a b hc G (s,w)=(s,normalizedGraph c s r R a b hc hs G w) := by
  simp [jointNormalizedGraph,cutoffTimeY,hs,normalizedGraph]

theorem jointAnnularEmbedding (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hl : 0<l) (hr : 0<r) (hrR : r≤R)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hemb : ∀ s (hs : s∈Icc l u), Function.Injective
      (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc (hl.trans_le hs.1).ne' G w.val)) :
    IsClosedEmbedding (fun p : Icc l u ×ˢ fixedAnnulus r R => jointNormalizedGraph c r R a b hc G p.val) := by
  haveI : CompactSpace (Icc l u ×ˢ fixedAnnulus r R) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.prod (fixedAnnulus_compact r R))
  have hC : ContinuousOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R) := by
    apply (jointNormalizedGraph_smooth c r R a b hc hG).continuousOn.mono
    intro p hp
    exact ⟨(hl.trans_le hp.1.1).ne',hsub p.1 hp.1 hp.2,
      hsub p.1 hp.1 ⟨by simpa [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)] using hrR,
        by simp [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)]⟩⟩
  apply Continuous.isClosedEmbedding (continuousOn_iff_continuous_restrict.mp hC)
  intro p q h
  change jointNormalizedGraph c r R a b hc G p.val=jointNormalizedGraph c r R a b hc G q.val at h
  have hs : p.val.1=q.val.1 := congrArg (fun z : ℝ × P=>z.1) h
  have he : (p.val.2^2,cutoffTimeY c r R a b hc G p.val.2 p.val.1)=
      (q.val.2^2,cutoffTimeY c r R a b hc G q.val.2 q.val.1) :=
    congrArg (fun z : ℝ × P=>z.2) h
  rw [←hs] at he
  simp only [cutoffTimeY,dif_pos (hl.trans_le p.property.1.1).ne'] at he
  have he' : normalizedGraph c p.val.1 r R a b hc (hl.trans_le p.property.1.1).ne' G p.val.2 =
      normalizedGraph c p.val.1 r R a b hc (hl.trans_le p.property.1.1).ne' G q.val.2 := he
  have hEq : (⟨p.val.2,p.property.2⟩ : fixedAnnulus r R)=⟨q.val.2,q.property.2⟩ :=
    hemb p.val.1 p.property.1 he'
  have hw : p.val.2=q.val.2 := congrArg Subtype.val hEq
  exact Subtype.ext (Prod.ext hs hw)

theorem localAnnulusRoot_inverse_eventually (w : ℂ) (hw : w≠0) :
    ∀ᶠ z in 𝓝 w, localAnnulusRoot w (z^2)=z := by
  have hdom := (localAnnulusRootDomain_open w).mem_nhds (localAnnulusRoot_center w hw).1
  have hC : ContinuousAt (fun z : ℂ => localAnnulusRoot w (z^2)) w := by
    have h := (localAnnulusRoot_smooth w).continuousOn.continuousAt hdom
    have hh : ContinuousAt (fun z : ℂ=>z^2) w := (continuous_id.pow 2).continuousAt
    exact h.comp' (x := w) hh
  have hsum : ContinuousAt (fun z : ℂ => localAnnulusRoot w (z^2)+z) w :=
    hC.add continuousAt_id
  have hnon : localAnnulusRoot w (w^2)+w≠0 := by
    rw [(localAnnulusRoot_center w hw).2,←two_mul]
    exact mul_ne_zero (by norm_num) hw
  have he := hsum.tendsto (isOpen_ne.mem_nhds hnon)
  filter_upwards [he] with z hz
  change localAnnulusRoot w (z^2)+z≠0 at hz
  have hs := localAnnulusRoot_sq w (z^2) hw
  have hm : (localAnnulusRoot w (z^2)-z)*(localAnnulusRoot w (z^2)+z)=0 := by
    linear_combination hs
  exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hz)

#print axioms jointAnnularEmbedding
#print axioms localAnnulusRoot_inverse_eventually
end ThomasYauPrimitive
