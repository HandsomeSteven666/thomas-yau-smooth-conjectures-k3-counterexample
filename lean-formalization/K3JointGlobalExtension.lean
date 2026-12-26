import K3JointPrescription
import K3ActualAnnularExtension
import K3JointInnerPatch
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem jointReplacement_inner_exists (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hab : a<b) (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (hra : r^2<a) (p : ℝ × P) (hp : p∈jointReplacement c r R a b l u hc G)
    (ha : ‖p.2.1‖<a) :
    ∃ (ht : p.1≠0) (q : Scaled c p.1), q.val=p.2 ∧
      p.1∈Icc l u ∧ replacementPrescription c r R a b l u hc G p =
        innerPrescription c R hc G p.1 ht q := by
  rcases hp with hi|hg
  · have hs : p.1≠0 := (hl.trans_le hi.1.1).ne'
    exact ⟨hs,⟨p.2,hi.2.2⟩,rfl,hi.1,replacementPrescription_inner c r R a b l u hc G p hi hs⟩
  · obtain ⟨z,hz,rfl⟩ := hg
    have hs : z.1≠0 := (hl.trans_le hz.1.1).ne'
    have hw : z.2∈annulusGood c z.1 := hsub z.1 hz.1 hz.2
    have ha' : Complex.normSq z.2<a := by rw [normSq_square_norm]; exact ha
    obtain ⟨he,hv⟩ := jointAnnulus_as_scaled c z.1 r R a b hc hs hG hab z.2 hw ha'
    refine ⟨hs,annulusLift c z.1 hc z.2,?_,hz.1,?_⟩
    · exact (congrArg Prod.snd (jointNormalizedGraph_value c r R a b hc G z.1 hs z.2)).trans he |>.symm
    · rw [replacementPrescription_annulus c r R a b l u hc hG hl hra hab hsub hInj ⟨z,hz⟩]
      change -jointFlux c R a b hc G z = innerPrescription c R hc G z.1 hs (annulusLift c z.1 hc z.2)
      rw [hv,jointFlux,dif_pos hs]

theorem actual_jointReplacement_local_cover (c r R a b l u : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hr : 0<r) (hrR : r≤R)
    (hra : r^2<a) (hab : a<b)
    (hss : ∀ s∈Icc l u, s^2≤r^2/4)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hemb : ∀ s (hs : s∈Icc l u), Function.Injective
      (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 (hl.trans_le hs.1).ne' G w.val)) :
    ∀ p : ℝ × P, ∃ V∈𝓝 p, ∃ f : ℝ × P→ℝ, ContDiffOn ℝ ∞ f V ∧
      ∀ q∈V, q∈jointReplacement c r R a b l u hc.1 G →
        f q=replacementPrescription c r R a b l u hc.1 G q := by
  have hK := jointReplacement_compact c r R a b l u hc hG hl hr hrR hss hsub
  have hEmb := jointAnnularEmbedding c r R a b l u hc.1 hG hl hr hrR hsub hemb
  have hInj : InjOn (jointNormalizedGraph c r R a b hc.1 G) (Icc l u ×ˢ fixedAnnulus r R) := by
    intro x hx y hy he
    have hEq : (⟨x,hx⟩ : Icc l u ×ˢ fixedAnnulus r R)=⟨y,hy⟩ := hEmb.injective he
    exact congrArg Subtype.val hEq
  intro p
  by_cases hp : p∈jointReplacement c r R a b l u hc.1 G
  · by_cases ha : ‖p.2.1‖<a
    · obtain ⟨hs,z,hz,ht,hv⟩ := jointReplacement_inner_exists c r R a b l u hc.1 hG hl hab hsub hInj hra p hp ha
      have hR : (R:ℂ)∈annulusGood c p.1 :=
        hsub p.1 ht ⟨by simpa [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)] using hrR,
        by simp [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)]⟩
      obtain ⟨U,hU,f,hf,hEq⟩ := jointInnerLocalPatch c R hc.1 hG p.1 ⟨hs,hR⟩ z
      let O : Set (ℝ × P) := {q | ‖q.2.1‖<a}
      have hO : IsOpen O := isOpen_lt ((continuous_fst.comp continuous_snd).norm) continuous_const
      have hUp : U∈𝓝 p := by simpa [hz,Prod.mk.eta] using hU
      refine ⟨U∩O,inter_mem hUp (hO.mem_nhds ha),f,hf.mono inter_subset_left,?_⟩
      intro q hq hqA
      obtain ⟨hs',z',hz',_,hv'⟩ := jointReplacement_inner_exists c r R a b l u hc.1 hG hl hab hsub hInj hra q hqA hq.2
      have he : (q.1,z'.val)=q := Prod.ext rfl hz'
      have hzU : (q.1,z'.val)∈U := he.symm ▸ hq.1
      simpa [innerPrescription,he] using (hEq q.1 hs' z' hzU).trans hv'.symm
    · have hlo : r^2<‖p.2.1‖ := hra.trans_le (le_of_not_gt ha)
      have hpA : p∈jointAnnularPiece c r R a b l u hc.1 G := hp.resolve_left (fun hi=>not_le_of_gt hlo hi.2.1)
      obtain ⟨z,hz,rfl⟩ := hpA
      obtain ⟨U,hU,hf,hEq⟩ := jointAnnularLocalPatch c r R a b l u hc.1 hG hl hr hrR hsub hemb ⟨z,hz⟩
      let O : Set (ℝ × P) := {q | r^2<‖q.2.1‖}
      have hO : IsOpen O := isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).norm)
      refine ⟨U∩O,inter_mem hU (hO.mem_nhds hlo),jointAnnulusHam c R a b hc.1 G z.2,
        hf.mono inter_subset_left,?_⟩
      intro q hq hqA
      have hqAnn : q∈jointAnnularPiece c r R a b l u hc.1 G :=
        hqA.resolve_left (fun hi=>not_le_of_gt hq.2 hi.2.1)
      obtain ⟨v,hv,rfl⟩ := hqAnn
      exact (hEq ⟨v,hv⟩ hq.1).trans
        (replacementPrescription_annulus c r R a b l u hc.1 hG hl hra hab hsub hInj ⟨v,hv⟩).symm
  · exact ⟨_,hK.isClosed.isOpen_compl.mem_nhds hp,fun _=>0,contDiffOn_const,
      fun q hq hqa=>False.elim (hq hqa)⟩

theorem actual_jointReplacement_compact_Hamiltonian (c r R a b l u : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hr : 0<r) (hrR : r≤R)
    (hra : r^2<a) (hab : a<b)
    (hss : ∀ s∈Icc l u, s^2≤r^2/4)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hemb : ∀ s (hs : s∈Icc l u), Function.Injective
      (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 (hl.trans_le hs.1).ne' G w.val))
    (U : Set (ℝ × P)) (hU : IsOpen U) (hKU : jointReplacement c r R a b l u hc.1 G⊆U) :
    ∃ H : ℝ × P→ℝ, ContDiff ℝ ∞ H ∧ HasCompactSupport H ∧ tsupport H⊆U ∧
      ∀ q∈jointReplacement c r R a b l u hc.1 G,
        H q=replacementPrescription c r R a b l u hc.1 G q :=
  smooth_compact_prescribed_extension _ U _ (jointReplacement_compact c r R a b l u hc hG hl hr hrR hss hsub)
    hU hKU (actual_jointReplacement_local_cover c r R a b l u hc hG hl hr hrR hra hab hss hsub hemb)

#print axioms actual_jointReplacement_compact_Hamiltonian
end ThomasYauPrimitive
