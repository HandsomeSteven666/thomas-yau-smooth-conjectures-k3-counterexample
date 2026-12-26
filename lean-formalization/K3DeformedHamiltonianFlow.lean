import K3DeformSupport
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauResidueTransition ThomasYauPrimitive
namespace ThomasYauDeform
local instance : T2Space Model := actualModel_hausdorff

theorem packet_flow_preserves_base (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hf : e.source⊆farBase) (m₀ : Model)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p r : Packet) (t s : ℝ) (z u v : P)
    (hz : z∈p.B) (hr : actualK3Flow e he H hH hK hU t s (p.chart.symm z)∈r.A) :
    let G := packetFlowMap e he H hH hK hU p r t s
    packetBeta r (G z) (fderiv ℝ G z u) (fderiv ℝ G z v)=packetBeta p z u v := by
  let D := DarbouxChart e he m₀
  let G := packetFlowMap e he H hH hK hU p r t s
  let m := p.chart.symm z
  by_cases hD : m∈D.source
  · let x := D m
    have hx : x∈e.target := D.map_source hD
    have h₁ : D.symm x=m := D.left_inv hD
    let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s
    have hFx : F x∈e.target := (HamiltonianFlow_preserves_region H hH hK t s e.target hU x).mpr hx
    have hflow : actualK3Flow e he H hH hK hU t s m = D.symm (F x) := by
      rw [←h₁,DarbouxChart_inv e he m₀ x hx,actualK3Flow_on_chart]
      exact (DarbouxChart_inv e he m₀ (F x) hFx).symm
    have hG : G z∈r.B := r.chart.map_source hr
    have hrD : r.chart.symm (G z)∈D.source := by
      change r.chart.symm (r.chart (actualK3Flow e he H hH hK hU t s m))∈D.source
      rw [r.chart.left_inv hr,hflow]
      exact D.map_target hFx
    change packetBeta r (G z) _ _=_
    rw [packetBeta_zero_Darboux e he hf r _ _ _ hG hrD,packetBeta_zero_Darboux e he hf p z u v hz hD]
  · let K := chartImage e he (projectedHamiltonianSupport H)
    have hn : m∉K := fun h=>hD (chartImage_subset_range e he _ h)
    have hKc : IsClosed K := (chartImage_compact e he (projectedHamiltonianSupport_compact H hK)
      (projectedHamiltonianSupport_sub H e.target hU)).isClosed
    have hfix := actualK3Flow_fixed_off_projected_chart_support e he H hH hK hU t s m hn
    have hr' : m∈r.A := hfix ▸ hr
    let J := p.chart.symm ≫ₕ r.chart
    have hj : z∈J.source := ⟨hz,hr'⟩
    have hneigh : p.chart.target ∩ p.chart.symm ⁻¹' Kᶜ∈𝓝 z :=
      (p.chart.continuousOn_invFun.isOpen_inter_preimage p.chart.open_target hKc.isOpen_compl).mem_nhds ⟨hz,hn⟩
    have hEq : G =ᶠ[𝓝 z] J := by
      filter_upwards [hneigh] with y hy
      change r.chart (actualK3Flow e he H hH hK hU t s (p.chart.symm y))=r.chart (p.chart.symm y)
      rw [actualK3Flow_fixed_off_projected_chart_support e he H hH hK hU t s _ hy.2]
    have hJ := ((p.smooth_overlap r).contDiffAt (J.open_source.mem_nhds hj)).differentiableAt (by simp)
    have hder := ((hJ.hasFDerivAt.restrictScalars ℝ).congr_of_eventuallyEq hEq).fderiv
    change packetBeta r (G z) (fderiv ℝ G z u) (fderiv ℝ G z v)=_
    rw [hEq.eq_of_nhds,hder]
    exact all_packet_base_compatible p r z u v hj

theorem packet_flow_base_contraction_zero (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hf : e.source⊆farBase) (m₀ : Model)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p : Packet) (s : ℝ) (z u : P) (hz : z∈p.B) :
    packetBeta p z (packetFlowVelocity e he H hH hK hU p s (p.chart.symm z)) u=0 := by
  let D := DarbouxChart e he m₀
  let m := p.chart.symm z
  by_cases hD : m∈D.source
  · exact packetBeta_zero_Darboux e he hf p z _ u hz hD
  · let K := chartImage e he (projectedHamiltonianSupport H)
    have hn : m∉K := fun h=>hD (chartImage_subset_range e he _ h)
    have hvel : packetFlowVelocity e he H hH hK hU p s m=0 := by
      have hEq : (fun t=>p.chart (actualK3Flow e he H hH hK hU s t m))=fun _=>p.chart m := by
        funext t
        rw [actualK3Flow_fixed_off_projected_chart_support e he H hH hK hU s t m hn]
      unfold packetFlowVelocity
      rw [hEq,deriv_const]
    change packetBeta p z (packetFlowVelocity e he H hH hK hU p s m) u=0
    rw [hvel,packetBeta_formula,map_zero]
    simp [area]

theorem packet_deformed_Hamiltonian_equation (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hf : e.source⊆farBase) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p : Packet) (s : ℝ) (z a : P) (hz : z∈p.B) :
    (deformedOmega k p z (packetFlowVelocity e he H hH hK hU p s (p.chart.symm z)) a).re=
      -fderiv ℝ (packetHamiltonian e he m₀ H p s) z a := by
  unfold deformedOmega
  rw [packet_flow_base_contraction_zero e he hf m₀ H hH hK hU p s z a hz]
  simpa using actual_packet_Hamiltonian_equation k q e he hm hs ht hd hw m₀ H hH hK hU p s z a hz

theorem packet_flow_preserves_deformed (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hf : e.source⊆farBase) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p r : Packet) (t s : ℝ) (z u v : P)
    (hz : z∈p.B) (hr : actualK3Flow e he H hH hK hU t s (p.chart.symm z)∈r.A) :
    let G := packetFlowMap e he H hH hK hU p r t s
    (deformedOmega k r (G z) (fderiv ℝ G z u) (fderiv ℝ G z v)).re=(deformedOmega k p z u v).re := by
  dsimp only
  unfold deformedOmega
  rw [Complex.add_re,Complex.add_re,Complex.ofReal_re,Complex.ofReal_re,
    actual_packet_flow_preserves_residue k q e he hm hs ht hd hw m₀ H hH hK hU p r t s z u v hz hr,
    packet_flow_preserves_base e he hf m₀ H hH hK hU p r t s z u v hz hr]

#print axioms packet_flow_preserves_base
#print axioms packet_deformed_Hamiltonian_equation
#print axioms packet_flow_preserves_deformed
end ThomasYauDeform
