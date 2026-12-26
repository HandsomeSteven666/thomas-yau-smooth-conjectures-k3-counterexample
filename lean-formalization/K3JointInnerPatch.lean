import K3JointReplacementCompact
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem ambientUnscaleLinear_actual (c s : ℝ) (hs : s≠0) (p : Scaled c s) :
    ambientUnscaleLinear s p.val=(unscaleActual c s hs p).val := by
  apply Prod.ext <;> simp [ambientUnscaleLinear,unscaleActual,PX,PY,smul_eq_mul,div_eq_mul_inv,mul_comm]

-- The core chart covers a genuine ambient neighborhood and agrees on all
-- scaled-curve points therein, including the inner annular collar.
theorem jointInnerLocalPatch (c R : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (s : ℝ) (hs : s∈refTimeDomain c R) (p : Scaled c s) :
    ∃ U∈𝓝 (s,p.val), ∃ H : ℝ × P→ℝ, ContDiffOn ℝ ∞ H U ∧
      ∀ (t : ℝ) (ht : t≠0) (q : Scaled c t), (t,q.val)∈U →
        H (t,q.val)= -scaleFluxPotential t G (unscaleActual c t ht q)+
          annulusFluxAt c t hc ht G (R:ℂ) := by
  let v := unscaleActual c s hs.1 p
  obtain ⟨C,hv,W,hW,hw,hC⟩ := actual_chart_ambient_smooth_cover c hc v
  obtain ⟨O,hO,hOS⟩ := isOpen_induced_iff.mp C.source_open
  have hsO : v.val∈O := by
    change v∈Subtype.val ⁻¹' O
    rw [hOS]
    exact hv
  let V := W∩O
  have hV : IsOpen V := hW.inter hO
  have hCs : ContDiffOn ℝ ∞ C.coord V := hC.mono inter_subset_left
  let D := normalizedInnerDomain R C V
  have hD : IsOpen D := normalizedInnerDomain_open R C V hV hCs
  have hpD : (s,p.val)∈D := by
    change ((s≠0 ∧ ambientUnscaleLinear s p.val∈V ∧ C.coord (ambientUnscaleLinear s p.val)∈C.target) ∧ s∈refTimeDomain c R)
    rw [ambientUnscaleLinear_actual c s hs.1 p]
    exact ⟨⟨hs.1,⟨hw,hsO⟩,by rw [C.coord_eq ⟨v,hv⟩]; exact (C.chart ⟨v,hv⟩).property⟩,hs⟩
  refine ⟨D,hD.mem_nhds hpD,normalizedInnerHam R hc G C,normalizedInnerHam_smooth R hc hG C V hV hCs,?_⟩
  intro t ht q hq
  have ho : (unscaleActual c t ht q).val∈O := by
    have hh : ambientUnscaleLinear t q.val∈V := hq.1.2.1
    rw [ambientUnscaleLinear_actual c t ht q] at hh
    exact hh.2
  have hsrc : unscaleActual c t ht q∈C.source := by
    rw [←hOS]; exact ho
  exact normalizedInnerHam_agrees_on_chart R hc G C t ht q.val ⟨unscaleActual c t ht q,hsrc⟩
    (ambientUnscaleLinear_actual c t ht q)

#print axioms ambientUnscaleLinear_actual
#print axioms jointInnerLocalPatch
end ThomasYauPrimitive
