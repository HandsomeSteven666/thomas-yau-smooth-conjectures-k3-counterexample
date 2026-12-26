import K3DeformBaseCoordinates
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

theorem base_adapted_derivative (p : Packet) (e : PartialHomeomorph H H)
    (hB : e.source⊆p.B) (he : ∀ x, (e x).1=packetBaseCoord p x)
    (_hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (x u : H) (hx : x∈e.target) :
    packetBaseD p (e.symm x) (fderiv ℂ e.symm x u)=u.1 := by
  have hb := hB (e.map_target hx)
  have hi := (p.smoothι.contDiffAt (p.openB.mem_nhds hb)).differentiableAt (by simp)
  have hd := (ht.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hcomp := ((T.hasFDerivAt.comp (e.symm x) hi.hasFDerivAt).comp x hd.hasFDerivAt)
  have hEq : (packetBaseCoord p ∘ e.symm) =ᶠ[𝓝 x] (fun y : H=>y.1) := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    change packetBaseCoord p (e.symm y)=y.1
    rw [←he,e.right_inv hy]
  have hder := (hcomp.congr_of_eventuallyEq hEq.symm).unique
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt (x:=x))
  exact congrArg (fun D : H→L[ℂ]ℂ=>D u) hder

theorem base_adapted_inverse_injective (e : PartialHomeomorph H H)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (x : H) (hx : x∈e.target) :
    Injective (fderiv ℂ e.symm x) := by
  have h₁ := (hs.contDiffAt (e.open_source.mem_nhds (e.map_target hx))).differentiableAt (by simp)
  have h₂ := (ht.contDiffAt (e.open_target.mem_nhds hx)).differentiableAt (by simp)
  have hEq : (e:H→H) ∘ e.symm =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_target.mem_nhds hx] with y hy
    exact e.right_inv hy
  have hd := ((h₁.hasFDerivAt.comp x h₂.hasFDerivAt).congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id x)
  intro u v huv
  have hU := congrArg (fun D : H→L[ℂ]H=>D u) hd
  have hV := congrArg (fun D : H→L[ℂ]H=>D v) hd
  change fderiv ℂ e (e.symm x) (fderiv ℂ e.symm x u)=u at hU
  change fderiv ℂ e (e.symm x) (fderiv ℂ e.symm x v)=v at hV
  rw [←hU,←hV,huv]

def adaptedCoefficient (k : ℂ) (p : Packet) (e : PartialHomeomorph H H) (x : H) : ℂ :=
    coefficient k p (e.symm x) * wedge (fderiv ℂ e.symm x (1,0)) (fderiv ℂ e.symm x (0,1))

theorem adapted_wedge_linear (D : H→L[ℂ]H) (u v : H) :
    wedge (D u) (D v)=wedge (D (1,0)) (D (0,1))*wedge u v := by
  have he (a : H) : D a=a.1 • D (1,0)+a.2 • D (0,1) := by
    rw [←map_smul,←map_smul,←map_add]
    congr 1
    simp
  rw [he u,he v]
  simp [wedge]
  ring

theorem adaptedCoefficient_ne (k : ℂ) (hk : k≠0) (p : Packet) (e : PartialHomeomorph H H)
    (hB : e.source⊆p.B) (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (x : H) (hx : x∈e.target) : adaptedCoefficient k p e x≠0 := by
  have hI := base_adapted_inverse_injective e hs ht x hx
  let D := fderiv ℂ e.symm x
  have hsur : Surjective D := LinearMap.surjective_of_injective hI
  obtain ⟨u,hu⟩ := hsur (1,0)
  obtain ⟨v,hv⟩ := hsur (0,1)
  have hw := adapted_wedge_linear D u v
  rw [hu,hv] at hw
  have hn : wedge (D (1,0)) (D (0,1))≠0 := by
    intro h
    rw [h,zero_mul] at hw
    norm_num [wedge] at hw
  exact mul_ne_zero (coefficient_ne_zero k hk p _ (hB (e.map_target hx))) hn

theorem adaptedCoefficient_smooth (k : ℂ) (p : Packet) (e : PartialHomeomorph H H)
    (hB : e.source⊆p.B) (ht : ContDiffOn ℂ ∞ e.symm e.target) :
    ContDiffOn ℂ ∞ (adaptedCoefficient k p e) e.target := by
  have hc := (coefficient_holomorphic k p).comp ht (fun x hx=>hB (e.map_target hx))
  have hd : ContDiffOn ℂ ∞ (fderiv ℂ e.symm) e.target :=
    ht.fderiv_of_isOpen e.open_target (by simp)
  have h1 := hd.clm_apply (contDiffOn_const : ContDiffOn ℂ ∞ (fun _ : H=>(1,0):H→H) e.target)
  have h2 := hd.clm_apply (contDiffOn_const : ContDiffOn ℂ ∞ (fun _ : H=>(0,1):H→H) e.target)
  exact hc.mul ((h1.fst.mul h2.snd).sub (h2.fst.mul h1.snd))

theorem actual_adapted_deformed_form (k : ℂ) (p : Packet) (e : PartialHomeomorph H H)
    (hB : e.source⊆p.B) (he : ∀ x, (e x).1=packetBaseCoord p x)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (x u v : H) (hx : x∈e.target) :
    deformedOmega k p (e.symm x) (fderiv ℂ e.symm x u) (fderiv ℂ e.symm x v)=
      adaptedCoefficient k p e x*wedge u v+
        ((Real.sqrt 3*density p.kind x.1*area u.1 v.1:ℝ):ℂ) := by
  unfold deformedOmega adaptedCoefficient
  rw [packetOmega_coefficient,adapted_wedge_linear,packetBeta_formula,
    base_adapted_derivative p e hB he hs ht x u hx,
    base_adapted_derivative p e hB he hs ht x v hx,
    ←he,e.right_inv hx,mul_assoc,mul_assoc]

#print axioms actual_adapted_deformed_form
#print axioms adaptedCoefficient_ne
#print axioms adaptedCoefficient_smooth
end ThomasYauDeform
