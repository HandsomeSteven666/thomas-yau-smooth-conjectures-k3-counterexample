import K3ActualGlobalMovingFiber
import K3DeformedMovingWitness
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauDeform ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

-- Actual compact K3 model, actual real-exact smoothing, actual stationary
-- Hamiltonian.  The ambient homeomorphism transports the entire compact
-- replacement torus including its unchanged cap, not just parameterized
-- points on a chart.
theorem actual_K3_full_moving_fiber_deformed_witness (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
      (r R a b B δ : ℝ),
      ActualRealExact c G ∧ e.source⊆farBase ∧ (e:P→P)=weightedMap q ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<B ∧ B<R^2 ∧ 0<δ ∧
      (∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p) ∧
      (∀ p∈e.source, ∀ v w : P, wedge (weightedMapD q p v) (weightedMapD q p w)=residueCoeff k p*wedge v w) ∧
      ∀ (l u : ℝ) (hl : 0<l), l≤u → u<δ →
        ∃ (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
          (hU : tsupport H⊆Prod.snd ⁻¹' e.target),
          (∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0) ∧
          (∀ p∈jointReplacement c r R a b l u hc.1 G,
            H p=replacementPrescription c r R a b l u hc.1 G p) ∧
          ∀ (t s : ℝ) (ht : t∈Ioo l u) (hs : s∈Ioo l u),
            actualK3Flow e he H hH hK hU t s '' globalReplacement e he c t r R a b hc.1 (hl.trans ht.1).ne' G =
              globalReplacement e he c s r R a b hc.1 (hl.trans hs.1).ne' G := by
  obtain ⟨c,hc,G,q,e,r,R,a,b,B,δ,hG,he,hfar,hmap,heS,heT,hr,hrR,hra,hab,hbB,hBR,hδ,hder,hd,hF⟩ :=
    actual_K3_moving_replacement_deformed_witness k hk
  refine ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hfar,hmap,heS,heT,hr,hrR,hra,hab,hbB,hBR,hδ,hder,hd,?_⟩
  intro l u hl hlu hu
  obtain ⟨H,hH,hK,hsub,hU,hstatic,hpres,hmap⟩ := hF l u hl hlu hu
  refine ⟨H,hH,hK,hU,hstatic,hpres,?_⟩
  intro t s ht hs
  exact actualK3Flow_globalReplacement e he H hH hK hU c r R a b B t s hc.1
    (hl.trans ht.1).ne' (hl.trans hs.1).ne' G hBR hstatic (hsub t ht) (hsub s hs) (hmap t s ht hs)

#print axioms actual_K3_full_moving_fiber_deformed_witness
end ThomasYauPrimitive
