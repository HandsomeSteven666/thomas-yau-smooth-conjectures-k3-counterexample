import K3HamiltonianPatchAgreement
import K3GlobalHamiltonianExtension
import K3ReplacementCompact
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def jointInnerPiece (c r l u : ℝ) : Set (ℝ × P) :=
  {p | p.1 ∈ Icc l u ∧ p.2∈innerPiece c p.1 r}

def jointNormalizedGraph (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (p : ℝ × ℂ) : ℝ × P := (p.1,p.2^2,cutoffTimeY c r R a b hc G p.2 p.1)

theorem jointNormalizedGraph_smooth (c r R a b : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (jointNormalizedGraph c r R a b hc G) (annulusJointDomain c R) :=
  contDiff_fst.contDiffOn.prodMk (cutoffJointGraph_smooth c r R a b hc hG)

def jointAnnularPiece (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ) : Set (ℝ × P) :=
  jointNormalizedGraph c r R a b hc G '' (Icc l u ×ˢ fixedAnnulus r R)

def jointReplacement (c r R a b l u : ℝ) (hc : 0<c) (G : Curve c→ℝ) : Set (ℝ × P) :=
  jointInnerPiece c r l u ∪ jointAnnularPiece c r R a b l u hc G

theorem jointInnerPiece_closed (c r l u : ℝ) : IsClosed (jointInnerPiece c r l u) := by
  have h₁ : IsClosed {p : ℝ × P | ‖p.2.1‖≤r^2} :=
    isClosed_le ((continuous_fst.comp continuous_snd).norm) continuous_const
  have h₂ : Continuous (fun p : ℝ × P => (p.2.1+(c:ℂ)*(p.1:ℂ)^2)*(p.2.1^2+(p.1:ℂ)^4)) := by fun_prop
  have h₃ : IsClosed {p : ℝ × P | p.2.2^2=(p.2.1+(c:ℂ)*(p.1:ℂ)^2)*(p.2.1^2+(p.1:ℂ)^4)} :=
    isClosed_eq ((continuous_snd.comp continuous_snd).pow 2) h₂
  exact (isClosed_Icc.preimage continuous_fst).inter (h₁.inter h₃)

theorem jointInnerPiece_compact (c r R l u : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hr : 0<r) (hrR : r≤R) (hss : ∀ s∈Icc l u, s^2≤r^2/4) :
    IsCompact (jointInnerPiece c r l u) := by
  apply ((isCompact_Icc.prod ((isCompact_closedBall (0:ℂ) (R^2)).prod
    (isCompact_closedBall (0:ℂ) (2*R^3))))).of_isClosed_subset (jointInnerPiece_closed c r l u)
  intro p hp
  obtain ⟨hx,hy⟩ := innerPiece_bound c p.1 r R hc hr hrR (hss p.1 hp.1) p.2 hp.2
  exact ⟨hp.1,by simpa [Metric.mem_closedBall,dist_zero_right] using hx,
    by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩

theorem jointAnnularPiece_compact (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hl : 0<l) (hr : 0<r) (hrR : r≤R)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s) :
    IsCompact (jointAnnularPiece c r R a b l u hc G) := by
  apply (isCompact_Icc.prod (fixedAnnulus_compact r R)).image_of_continuousOn
  apply (jointNormalizedGraph_smooth c r R a b hc hG).continuousOn.mono
  intro p hp
  exact ⟨(hl.trans_le hp.1.1).ne',hsub p.1 hp.1 hp.2,
    hsub p.1 hp.1 ⟨by simpa [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)] using hrR,
      by simp [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)]⟩⟩

theorem jointReplacement_compact (c r R a b l u : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hr : 0<r) (hrR : r≤R)
    (hss : ∀ s∈Icc l u, s^2≤r^2/4)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s) :
    IsCompact (jointReplacement c r R a b l u hc.1 G) :=
  (jointInnerPiece_compact c r R l u ⟨hc.1.le,hc.2.le⟩ hr hrR hss).union
    (jointAnnularPiece_compact c r R a b l u hc.1 hG hl hr hrR hsub)

#print axioms jointReplacement_compact
end ThomasYauPrimitive
