import EllipticCompactGlue
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauInner
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem actualReplacement_ellipticTopology (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hbR : b<R^2) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val))
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target)
    (hdisc : ∀ w : ℂ, ‖w‖≤R → cuspParam w∈e.target) :
    Nonempty (globalReplacement e he c s r R a b hc.1 hs G ≃ₜ OnePoint (Scaled c s)) := by
  obtain ⟨h1⟩ := actualCapGlueHomeo q hq e he hmap hdef c s r R a b hc hs hG hr hrR hss hab hra hbR hsub hEmb ht hdisc
  obtain ⟨h2⟩ := ellipticCompactGlueHomeo q hq c s r R hc hr hrR hss hsub
  exact ⟨h1.symm.trans h2⟩

#print axioms actualReplacement_ellipticTopology
end ThomasYauCuspChart
