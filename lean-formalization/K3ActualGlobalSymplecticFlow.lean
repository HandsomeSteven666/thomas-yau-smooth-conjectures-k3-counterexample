import K3ActualGlobalHamiltonianEquation
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

def packetFlowMap (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p r : Packet) (t s : ℝ) (z : P) : P :=
    r.chart (actualK3Flow e he H hH hK hU t s (p.chart.symm z))

theorem actual_packet_flow_preserves_residue (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p r : Packet) (t s : ℝ) (z u v : P)
    (hz : z∈p.B) (hr : actualK3Flow e he H hH hK hU t s (p.chart.symm z)∈r.A) :
    let G := packetFlowMap e he H hH hK hU p r t s
    (packetOmega k r (G z) (fderiv ℝ G z u) (fderiv ℝ G z v)).re=(packetOmega k p z u v).re := by
  let D := DarbouxChart e he m₀
  let C := D.symm ≫ₕ p.chart
  let B := D.symm ≫ₕ r.chart
  let G := packetFlowMap e he H hH hK hU p r t s
  let m := p.chart.symm z
  have hmA : m∈p.A := p.chart.map_target hz
  by_cases hD : m∈D.source
  · let x := D m
    let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s
    have hx : x∈C.source := ⟨D.map_source hD,by change D.symm (D m)∈p.A; rw [D.left_inv hD]; exact hmA⟩
    have h₁ : D.symm x=m := D.left_inv hD
    have h₂ : C x=z := by change p.chart (D.symm x)=_; rw [h₁]; exact p.chart.right_inv hz
    have hFx : F x∈D.target := (HamiltonianFlow_preserves_region H hH hK t s e.target hU x).mpr hx.1
    have hflow : actualK3Flow e he H hH hK hU t s m = D.symm (F x) := by
      rw [←h₁,DarbouxChart_inv e he m₀ x hx.1,actualK3Flow_on_chart]
      exact (DarbouxChart_inv e he m₀ (F x) hFx).symm
    have hB : F x∈B.source := by
      refine ⟨hFx,?_⟩
      change D.symm (F x)∈r.A
      rw [←hflow]
      exact hr
    have hC : ContDiffOn ℂ ∞ C C.source := Darboux_to_packet e he m₀ p ht
    have hCs : ContDiffOn ℂ ∞ C.symm C.target := by
      rw [PartialHomeomorph.trans_symm_eq_symm_trans_symm]
      exact packet_to_Darboux e he m₀ p hs
    have hB' : ContDiffOn ℂ ∞ B B.source := Darboux_to_packet e he m₀ r ht
    have hc := (hC.contDiffAt (C.open_source.mem_nhds hx)).differentiableAt (by simp)
    have hb := (hB'.contDiffAt (B.open_source.mem_nhds hB)).differentiableAt (by simp)
    have hcs := ((hCs.restrict_scalars (𝕜:=ℝ)).contDiffAt (C.open_target.mem_nhds (C.map_source hx))).differentiableAt (by simp)
    have hF := actualHamiltonianFlow_Cinfty_symplectic H hH hK t s
    have hF' := (hF.1.differentiable (by simp) x)
    have hpair := Darboux_packet_derivative_inverse e he hs ht m₀ p x hx
    have hEq : G =ᶠ[𝓝 z] (B∘F∘C.symm) := by
      have hz' : z∈C.target := h₂ ▸ C.map_source hx
      filter_upwards [C.open_target.mem_nhds hz'] with y hy
      have hy' : C.symm y∈C.source := C.map_target hy
      have hyD := hy'.1
      have hm' : D.symm (C.symm y)=p.chart.symm y := D.left_inv hy.2
      change r.chart (actualK3Flow e he H hH hK hU t s (p.chart.symm y))=r.chart (D.symm (F (C.symm y)))
      rw [←hm',DarbouxChart_inv e he m₀ _ hyD,actualK3Flow_on_chart,
          DarbouxChart_inv e he m₀ _ ((HamiltonianFlow_preserves_region H hH hK t s e.target hU (C.symm y)).mpr hyD)]
    have heq0 : C.symm z=x := by rw [←h₂,C.left_inv hx]
    have hcs' : HasFDerivAt C.symm (fderiv ℝ C.symm z) z := by rw [←h₂]; exact hcs.hasFDerivAt
    have hF'' : HasFDerivAt F (fderiv ℝ F x) (C.symm z) := by rw [heq0]; exact hF'.hasFDerivAt
    have hB'' : HasFDerivAt B (fderiv ℝ B (F x)) (F (C.symm z)) := by
      rw [heq0]
      exact (hb.restrictScalars ℝ).hasFDerivAt
    have hh := ((hB''.comp z (hF''.comp z hcs')).congr_of_eventuallyEq hEq).fderiv
    have hder (a : P) : fderiv ℝ G z a=fderiv ℝ B (F x) (fderiv ℝ F x (fderiv ℝ C.symm z a)) :=
      congrArg (fun L : P→L[ℝ]P=>L a) hh
    have hval : G z=B (F x) := by change r.chart (actualK3Flow e he H hH hK hU t s m)=_; rw [hflow]; rfl
    let a := fderiv ℝ C.symm z u
    let b := fderiv ℝ C.symm z v
    have hau : fderiv ℝ C x a=u := by unfold a; rw [←h₂]; exact hpair.2 u
    have hav : fderiv ℝ C x b=v := by unfold b; rw [←h₂]; exact hpair.2 v
    have hpull := actual_Darboux_packet_residue k q e he hm hs ht hd hw m₀ p x a b hx
    have hpull' := actual_Darboux_packet_residue k q e he hm hs ht hd hw m₀ r (F x)
      (fderiv ℝ F x a) (fderiv ℝ F x b) hB
    change packetOmega k p (C x) (fderiv ℂ C x a) (fderiv ℂ C x b)=_ at hpull
    rw [←real_fderiv_complex _ _ hc,←real_fderiv_complex _ _ hc,hau,hav,h₂] at hpull
    change packetOmega k r (B (F x)) (fderiv ℂ B (F x) (fderiv ℝ F x a))
      (fderiv ℂ B (F x) (fderiv ℝ F x b))=_ at hpull'
    rw [←real_fderiv_complex _ _ hb,←real_fderiv_complex _ _ hb] at hpull'
    change (packetOmega k r (G z) (fderiv ℝ G z u) (fderiv ℝ G z v)).re=_
    rw [hval,hder u,hder v,hpull',hpull]
    exact hF.2.2 x a b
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
    change (packetOmega k r (G z) (fderiv ℝ G z u) (fderiv ℝ G z v)).re=_
    rw [hEq.eq_of_nhds,hder]
    change (packetOmega k r (J z) (fderiv ℂ J z u) (fderiv ℂ J z v)).re=_
    rw [all_packet_residue_compatible k p r z u v hj]

#print axioms actual_packet_flow_preserves_residue
end ThomasYauPrimitive
