import InnerAnnulusGlue
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart ThomasYauGlue
namespace ThomasYauInner

theorem annulusChange_fix (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hab : a<b) (hra : r^2<a)
    (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc hs G w.val))
    (p : scaledAnnulus c s r R) :
    (‖p.val.1‖≤r^2 ∨ ‖(annulusChangeHomeo c s r R a b hc hs G hsub hEmb p).val.1‖≤r^2) →
      (annulusChangeHomeo c s r R a b hc hs G hsub hEmb p).val=p.val := by
  obtain ⟨w,hw,hwv⟩ := p.property
  have hparam : p=⟨scaledGraph c s w,⟨w,hw,rfl⟩⟩ := Subtype.ext hwv.symm
  rw [hparam,annulusChange_on_graph c s r R a b hc hs G hsub hEmb ⟨w,hw⟩]
  change (‖w^2‖≤r^2 ∨ ‖w^2‖≤r^2) → _
  intro hh
  have hh' := hh.elim id id
  have hinner : Complex.normSq w<a := by rw [normSq_square_norm]; exact hh'.trans_lt hra
  exact Prod.ext rfl (normalizedCutoff_inner c s r R a b hc hs hG hab w (hsub hw) hinner)

theorem annulusChange_preserves_inner (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hab : a<b) (hra : r^2<a)
    (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc hs G w.val))
    (p : scaledAnnulus c s r R) :
    (annulusChangeHomeo c s r R a b hc hs G hsub hEmb p).val∈innerPiece c s r ↔
      p.val∈innerPiece c s r := by
  constructor
  · intro hp
    have h := annulusChange_fix c s r R a b hc hs hG hab hra hsub hEmb p (Or.inr hp.1)
    rwa [← h]
  · intro hp
    rw [annulusChange_fix c s r R a b hc hs hG hab hra hsub hEmb p (Or.inl hp.1)]
    exact hp

def actualReplacementHomeo (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hr : 0<r) (hR : r≤R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val)) :
    innerPiece c s R ≃ₜ replacementSet c s r R a b hc.1 hs G := by
  let e := annulusChangeHomeo c s r R a b hc.1 hs G hsub hEmb
  have hA := innerPiece_compact c s r R ⟨hc.1.le,hc.2.le⟩ hr hR hss
  have hB : IsCompact (scaledAnnulus c s r R) := (fixedAnnulus_compact r R).image_of_continuousOn
    ((continuousOn_id.pow 2).prodMk ((annulusY_smooth c s).continuousOn.mono hsub))
  have hfix : ∀ p : scaledAnnulus c s r R, p.val∈innerPiece c s r → (e p).val=p.val :=
    fun p hp => annulusChange_fix c s r R a b hc.1 hs hG hab hra hsub hEmb p (Or.inl hp.1)
  have hpres := annulusChange_preserves_inner c s r R a b hc.1 hs hG hab hra hsub hEmb
  exact (Homeomorph.setCongr (innerAnnulus_union c s r R hr.le hR hsub)).trans
    (gluedHomeo _ _ _ e hA hB hfix hpres)

theorem actualReplacement_homotopy (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hR : r≤R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val)) :
    Nonempty (ContinuousMap.HomotopyEquiv (replacementSet c s r R a b hc.1 hs G) ActualBouquet) := by
  have hss' : s^2≤R^2/4 := by
    have h : r^2≤R^2 := by gcongr
    linarith
  obtain ⟨he⟩ := inner_small_homotopy c s R hc hs hss'
  exact ⟨(actualReplacementHomeo c s r R a b hc hs hG hr hR hss hab hra hsub hEmb).symm.toHomotopyEquiv.trans he⟩
#print axioms actualReplacementHomeo
#print axioms actualReplacement_homotopy
end ThomasYauInner
