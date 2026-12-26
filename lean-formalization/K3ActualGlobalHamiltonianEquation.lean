import K3PacketHamiltonianEquation
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

theorem actual_packet_contraction_in_Darboux (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p : Packet) (s : ℝ) (x a : P)
    (hx : x∈((DarbouxChart e he m₀).symm ≫ₕ p.chart).source) :
    let D := DarbouxChart e he m₀
    let C := D.symm ≫ₕ p.chart
    (packetOmega k p (C x) (packetFlowVelocity e he H hH hK hU p s (D.symm x)) a).re=
      - fderiv ℝ (packetHamiltonian e he m₀ H p s) (C x) a := by
  let D := DarbouxChart e he m₀
  let C := D.symm ≫ₕ p.chart
  let v := fderiv ℝ C.symm (C x) a
  have hpair := Darboux_packet_derivative_inverse e he hs ht m₀ p x hx
  have ha : fderiv ℝ C x v=a := hpair.2 a
  have hC := ((Darboux_to_packet e he m₀ p ht).contDiffAt (C.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hvel := packetFlowVelocity_in_Darboux e he ht m₀ H hH hK hU p s x hx
  have hchain := packetHamiltonian_chain e he hs ht m₀ H hH p s x v hx
  have hres := actual_Darboux_packet_residue k q e he hm hs ht hd hw m₀ p x (spatialHamiltonianField H (s,x)) v hx
  change (packetOmega k p (C x) (packetFlowVelocity e he H hH hK hU p s (D.symm x)) a).re=_
  change packetFlowVelocity e he H hH hK hU p s (D.symm x)=fderiv ℝ C x (spatialHamiltonianField H (s,x)) at hvel
  change fderiv ℝ (packetHamiltonian e he m₀ H p s) (C x) (fderiv ℝ C x v)=_ at hchain
  rw [ha] at hchain
  rw [hvel,←ha,real_fderiv_complex _ _ hC,real_fderiv_complex _ _ hC]
  rw [hres]
  rw [←real_fderiv_complex _ _ hC,ha,hchain]
  exact spatialHamiltonianField_contract H (s,x) v

theorem actual_packet_Hamiltonian_equation (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p : Packet) (s : ℝ) (z a : P)
    (hz : z∈p.B) :
    (packetOmega k p z (packetFlowVelocity e he H hH hK hU p s (p.chart.symm z)) a).re=
      -fderiv ℝ (packetHamiltonian e he m₀ H p s) z a := by
  let D := DarbouxChart e he m₀
  let C := D.symm ≫ₕ p.chart
  let m := p.chart.symm z
  have hmA : m∈p.A := p.chart.map_target hz
  by_cases hD : m∈D.source
  · let x := D m
    have hx : x∈C.source := ⟨D.map_source hD,by change D.symm (D m)∈p.A; rw [D.left_inv hD]; exact hmA⟩
    have h₁ : D.symm x=m := D.left_inv hD
    have h₂ : C x=z := by change p.chart (D.symm x)=_; rw [h₁]; exact p.chart.right_inv hz
    have h := actual_packet_contraction_in_Darboux k q e he hm hs ht hd hw m₀ H hH hK hU p s x a hx
    change (packetOmega k p (C x) (packetFlowVelocity e he H hH hK hU p s (D.symm x)) a).re=
      -fderiv ℝ (packetHamiltonian e he m₀ H p s) (C x) a at h
    rwa [h₁,h₂] at h
  · let K := chartImage e he (projectedHamiltonianSupport H)
    have hn : m∉K := fun h=>hD (chartImage_subset_range e he _ h)
    have hKc : IsClosed K := (chartImage_compact e he (projectedHamiltonianSupport_compact H hK)
      (projectedHamiltonianSupport_sub H e.target hU)).isClosed
    have hvel : packetFlowVelocity e he H hH hK hU p s m=0 := by
      have hEq : (fun t=>p.chart (actualK3Flow e he H hH hK hU s t m))=fun _=>p.chart m := by
        funext t
        rw [actualK3Flow_fixed_off_projected_chart_support e he H hH hK hU s t m hn]
      unfold packetFlowVelocity
      rw [hEq,deriv_const]
    have hneigh : p.chart.target ∩ p.chart.symm ⁻¹' Kᶜ∈𝓝 z :=
      (p.chart.continuousOn_invFun.isOpen_inter_preimage p.chart.open_target hKc.isOpen_compl).mem_nhds ⟨hz,hn⟩
    have hzero : packetHamiltonian e he m₀ H p s =ᶠ[𝓝 z] (fun _=>0) := by
      filter_upwards [hneigh] with y hy
      exact globalHamiltonian_off_projected e he m₀ H s _ hy.2
    have hder : fderiv ℝ (packetHamiltonian e he m₀ H p s) z=0 :=
      ((hasFDerivAt_const (0:ℝ) z).congr_of_eventuallyEq hzero).fderiv
    change (packetOmega k p z (packetFlowVelocity e he H hH hK hU p s m) a).re=_
    rw [hvel,hder,packetOmega_coefficient]
    simp [wedge]

#print axioms actual_packet_contraction_in_Darboux
#print axioms actual_packet_Hamiltonian_equation
end ThomasYauPrimitive
