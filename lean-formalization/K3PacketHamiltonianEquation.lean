import K3GlobalHamiltonianFunction
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauPrimitive

def packetHamiltonian (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model)
    (H : ℝ×P→ℝ) (p : Packet) (s : ℝ) (z : P) : ℝ :=
    globalHamiltonianFunction e he m₀ H (s,p.chart.symm z)

def packetFlowVelocity (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p : Packet) (s : ℝ) (m : Model) : P :=
    deriv (fun t=>p.chart (actualK3Flow e he H hH hK hU s t m)) s

theorem real_fderiv_complex (f : P→P) (x : P) (h : DifferentiableAt ℂ f x) (v : P) :
    fderiv ℝ f x v=fderiv ℂ f x v := by
  rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
  rfl

-- The actual packet/Darboux map is a real differential isomorphism, directly
-- from the genuine inverse overlap and differentiability.
theorem Darboux_packet_derivative_inverse (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (m₀ : Model) (p : Packet) (x : P) (hx : x∈((DarbouxChart e he m₀).symm ≫ₕ p.chart).source) :
    let C := (DarbouxChart e he m₀).symm ≫ₕ p.chart
    (∀ u, fderiv ℝ C.symm (C x) (fderiv ℝ C x u)=u) ∧
    (∀ u, fderiv ℝ C x (fderiv ℝ C.symm (C x) u)=u) := by
  let C := (DarbouxChart e he m₀).symm ≫ₕ p.chart
  have hC : ContDiffOn ℂ ∞ C C.source := Darboux_to_packet e he m₀ p ht
  have hCs : ContDiffOn ℂ ∞ C.symm C.target := by
    rw [PartialHomeomorph.trans_symm_eq_symm_trans_symm]
    exact packet_to_Darboux e he m₀ p hs
  have h₁ := ((hC.restrict_scalars (𝕜:=ℝ)).contDiffAt (C.open_source.mem_nhds hx)).differentiableAt (by simp)
  have h₂ := ((hCs.restrict_scalars (𝕜:=ℝ)).contDiffAt (C.open_target.mem_nhds (C.map_source hx))).differentiableAt (by simp)
  have hleft : (C.symm:P→P)∘C =ᶠ[𝓝 x] id := by
    filter_upwards [C.open_source.mem_nhds hx] with y hy
    exact C.left_inv hy
  have hright : (C:P→P)∘C.symm =ᶠ[𝓝 (C x)] id := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hx)] with y hy
    exact C.right_inv hy
  have hcomp := h₂.hasFDerivAt.comp x h₁.hasFDerivAt
  have h₁' : HasFDerivAt C (fderiv ℝ C x) (C.symm (C x)) := by rw [C.left_inv hx]; exact h₁.hasFDerivAt
  have hcomp' := h₁'.comp (C x) h₂.hasFDerivAt
  have heq := (hcomp.congr_of_eventuallyEq hleft.symm).unique (hasFDerivAt_id x)
  have heq' := (hcomp'.congr_of_eventuallyEq hright.symm).unique (hasFDerivAt_id (C x))
  exact ⟨fun u=>congrArg (fun L : P→L[ℝ]P=>L u) heq,
    fun u=>congrArg (fun L : P→L[ℝ]P=>L u) heq'⟩

theorem packetHamiltonian_chain (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H)
    (p : Packet) (s : ℝ) (x v : P) (hx : x∈((DarbouxChart e he m₀).symm ≫ₕ p.chart).source) :
    let C := (DarbouxChart e he m₀).symm ≫ₕ p.chart
    fderiv ℝ (packetHamiltonian e he m₀ H p s) (C x) (fderiv ℝ C x v)=fderiv ℝ H (s,x) (0,v) := by
  let D := DarbouxChart e he m₀
  let C := D.symm ≫ₕ p.chart
  have hC : ContDiffOn ℂ ∞ C C.source := Darboux_to_packet e he m₀ p ht
  have hCs : ContDiffOn ℂ ∞ C.symm C.target := by
    rw [PartialHomeomorph.trans_symm_eq_symm_trans_symm]
    exact packet_to_Darboux e he m₀ p hs
  have hC' := ((hC.restrict_scalars (𝕜:=ℝ)).contDiffAt (C.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hCs' := ((hCs.restrict_scalars (𝕜:=ℝ)).contDiffAt (C.open_target.mem_nhds (C.map_source hx))).differentiableAt (by simp)
  have hpair := Darboux_packet_derivative_inverse e he hs ht m₀ p x hx
  have heq : packetHamiltonian e he m₀ H p s =ᶠ[𝓝 (C x)] (fun y=>H (s,C.symm y)) := by
    filter_upwards [C.open_target.mem_nhds (C.map_source hx)] with y hy
    have hy' : C.symm y∈C.source := C.map_target hy
    have hD : p.chart.symm y∈D.source := hy.2
    have hh : D (p.chart.symm y)=C.symm y := rfl
    change globalHamiltonianFunction e he m₀ H (s,p.chart.symm y)=_
    rw [globalHamiltonian_on e he m₀ H s _ hD]
    exact congrArg (fun z=>H (s,z)) hh
  have hH' := (hH.differentiable (by simp) (s,C.symm (C x))).hasFDerivAt
  have hconst : HasFDerivAt (fun _ : P=>s) (0:P→L[ℝ]ℝ) (C x) := hasFDerivAt_const _ _
  have hh := hH'.comp (C x) (hconst.prodMk hCs'.hasFDerivAt)
  have hh' := (hh.congr_of_eventuallyEq heq).fderiv
  change fderiv ℝ (packetHamiltonian e he m₀ H p s) (C x) (fderiv ℝ C x v)=_
  rw [hh']
  change fderiv ℝ H (s,C.symm (C x)) (0,fderiv ℝ C.symm (C x) (fderiv ℝ C x v))=_
  rw [C.left_inv hx,hpair.1 v]

theorem packetFlowVelocity_in_Darboux (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (m₀ : Model) (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (p : Packet) (s : ℝ) (x : P)
    (hx : x∈((DarbouxChart e he m₀).symm ≫ₕ p.chart).source) :
    let C := (DarbouxChart e he m₀).symm ≫ₕ p.chart
    packetFlowVelocity e he H hH hK hU p s ((DarbouxChart e he m₀).symm x)=
      fderiv ℝ C x (spatialHamiltonianField H (s,x)) := by
  let D := DarbouxChart e he m₀
  let C := D.symm ≫ₕ p.chart
  let V := spatialHamiltonianField H
  let hV := spatialHamiltonianField_smooth H hH
  let hk := spatialHamiltonianField_compact H hK
  let F := globalFieldFlow V hV hk s x
  have hx' : x∈e.target := hx.1
  have hC : ContDiffOn ℂ ∞ C C.source := Darboux_to_packet e he m₀ p ht
  have hF := globalFieldFlow_deriv V hV hk s x s
  have hF0 := globalFieldFlow_initial V hV hk s x
  have hC' := ((hC.restrict_scalars (𝕜:=ℝ)).contDiffAt (C.open_source.mem_nhds hx)).differentiableAt (by simp)
  have hEq : (fun t=>p.chart (actualK3Flow e he H hH hK hU s t (D.symm x))) = fun t=>C (F t) := by
    funext t
    have ht' : F t∈e.target := (HamiltonianFlow_preserves_region H hH hK s t e.target hU x).mpr hx'
    rw [DarbouxChart_inv e he m₀ x hx',actualK3Flow_on_chart]
    change p.chart (actualDarbouxEmbed e he ⟨F t,ht'⟩)=p.chart (D.symm (F t))
    rw [DarbouxChart_inv e he m₀ _ ht']
  have hF₁ : HasDerivAt F (V (s,x)) s := by
    rw [hF0] at hF
    exact hF
  have hC'' : HasFDerivAt C (fderiv ℝ C x) (F s) := by
    change HasFDerivAt C _ (globalFieldFlow V hV hk s x s)
    rw [hF0]; exact hC'.hasFDerivAt
  have hh := hC''.comp_hasDerivAt s hF₁
  unfold packetFlowVelocity
  change deriv (fun t=>p.chart (actualK3Flow e he H hH hK hU s t (D.symm x))) s=fderiv ℝ C x (V (s,x))
  rw [hEq]
  exact hh.deriv

#print axioms Darboux_packet_derivative_inverse
#print axioms packetHamiltonian_chain
#print axioms packetFlowVelocity_in_Darboux
end ThomasYauPrimitive
