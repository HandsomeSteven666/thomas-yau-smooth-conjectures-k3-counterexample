import K3ActualGlobalMovingFiber
import K3AllTimeFlowC1
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

-- Actual full compact moving K3 fiber, with genuine C1 symplectic
-- Darboux-coordinate flow.  This does not assert a smooth manifold
-- structure on the whole compact Model or C-infinity flow dependence.
theorem actual_K3_full_moving_fiber_C1_symplectic_flow (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
      (r R a b B δ : ℝ),
      ActualRealExact c G ∧ (e:P→P)=weightedMap q ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<B ∧ B<R^2 ∧ 0<δ ∧
      (∀ p∈e.source, ∀ v w : P, wedge (weightedMapD q p v) (weightedMapD q p w)=residueCoeff k p*wedge v w) ∧
      ∀ (l u : ℝ) (hl : 0<l), l≤u → u<δ →
        ∃ (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
          (hU : tsupport H⊆Prod.snd ⁻¹' e.target),
          (∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0) ∧
          (∀ p∈jointReplacement c r R a b l u hc.1 G,
            H p=replacementPrescription c r R a b l u hc.1 G p) ∧
          (∀ (t s : ℝ) (ht : t∈Ioo l u) (hs : s∈Ioo l u),
            actualK3Flow e he H hH hK hU t s '' globalReplacement e he c t r R a b hc.1 (hl.trans ht.1).ne' G =
              globalReplacement e he c s r R a b hc.1 (hl.trans hs.1).ne' G) ∧
          ∀ t s,
            let F := globalFieldFlowHomeo (spatialHamiltonianField H)
              (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t s
            ContDiff ℝ 1 (F:P→P) ∧ ContDiff ℝ 1 (F.symm:P→P) ∧
              ∀ x v w, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re := by
  obtain ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hmap,hr,hrR,hra,hab,hbB,hBR,hδ,hd,hF⟩ :=
    actual_K3_full_moving_fiber_topological_flow k hk
  refine ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hmap,hr,hrR,hra,hab,hbB,hBR,hδ,hd,?_⟩
  intro l u hl hlu hu
  obtain ⟨H,hH,hK,hU,hstatic,hpres,hmove⟩ := hF l u hl hlu hu
  exact ⟨H,hH,hK,hU,hstatic,hpres,hmove,actualHamiltonianFlow_C1_symplectic H hH hK⟩

#print axioms actual_K3_full_moving_fiber_C1_symplectic_flow
end ThomasYauPrimitive
