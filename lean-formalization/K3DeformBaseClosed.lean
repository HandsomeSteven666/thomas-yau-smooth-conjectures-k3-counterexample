import K3DeformSupport
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition
namespace ThomasYauDeform

theorem density_smooth (i : Kind) : ContDiff ℝ ∞ (density i) := by
  cases i
  exact rho_smooth
  exact rho_smooth
  exact rhoInv_smooth
  exact rhoInv_smooth

theorem packetBaseCoord_complex_smooth (p : Packet) : ContDiffOn ℂ ∞ (packetBaseCoord p) p.B :=
  T.contDiff.comp_contDiffOn p.smoothι

theorem packetBaseCoord_real_smooth (p : Packet) : ContDiffOn ℝ ∞ (packetBaseCoord p) p.B :=
  (packetBaseCoord_complex_smooth p).restrict_scalars (𝕜:=ℝ)

theorem packetBaseD_real (p : Packet) (z : H) (hz : z∈p.B) (u : H) :
    fderiv ℝ (packetBaseCoord p) z u=packetBaseD p z u := by
  have hi := ((p.smoothι.contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
  have h := T.hasFDerivAt.comp z hi
  change fderiv ℝ (T ∘ p.ι) z u=packetBaseD p z u
  rw [(h.restrictScalars ℝ).fderiv]
  rfl

theorem area_chain_deriv (g h : H→ℂ) (z u : H) (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) :
    fderiv ℝ (fun x=>area (g x) (h x)) z u =
      area (fderiv ℝ g z u) (h z)+area (g z) (fderiv ℝ h z u) := by
  have gR := Complex.reCLM.hasFDerivAt.comp z hg.hasFDerivAt
  have gI := Complex.imCLM.hasFDerivAt.comp z hg.hasFDerivAt
  have hR := Complex.reCLM.hasFDerivAt.comp z hh.hasFDerivAt
  have hI := Complex.imCLM.hasFDerivAt.comp z hh.hasFDerivAt
  have hd := (gR.mul hI).sub (gI.mul hR)
  change fderiv ℝ (fun x=>(g x).re * (h x).im - (g x).im*(h x).re) z u=_
  have hh' := congrArg (fun L : H→L[ℝ]ℝ=>L u) hd.fderiv
  change (fderiv ℝ (fun x=> (g x).re*(h x).im-(g x).im*(h x).re) z) u = _ at hh'
  rw [hh']
  simp [area,Complex.reCLM,Complex.imCLM]
  ring

theorem area_chain_differentiable (g h : H→ℂ) (z : H) (hg : DifferentiableAt ℝ g z)
    (hh : DifferentiableAt ℝ h z) : DifferentiableAt ℝ (fun x=>area (g x) (h x)) z := by
  have gR := Complex.reCLM.differentiableAt.comp z hg
  have gI := Complex.imCLM.differentiableAt.comp z hg
  have hR := Complex.reCLM.differentiableAt.comp z hh
  have hI := Complex.imCLM.differentiableAt.comp z hh
  exact (gR.mul hI).sub (gI.mul hR)

theorem beta_cyclic_density (L : ℂ→L[ℝ]ℝ) (a b c : ℂ) :
    L a*area b c+L b*area c a+L c*area a b=0 := by
  have hL (x : ℂ) : L x=x.re*L 1+x.im*L Complex.I := by
    rw [←smul_eq_mul,←smul_eq_mul,←map_smul,←map_smul,←map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [hL a,hL b,hL c]
  unfold area
  ring

theorem packetBeta_closed (p : Packet) (z u v w : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>packetBeta p x v w) z u+
    fderiv ℝ (fun x=>packetBeta p x w u) z v+
    fderiv ℝ (fun x=>packetBeta p x u v) z w=0 := by
  let g := packetBaseCoord p
  let D := density p.kind
  let A := fderiv ℝ g z
  let B := fderiv ℝ (fderiv ℝ g) z
  have hg := (packetBaseCoord_real_smooth p).contDiffAt (p.openB.mem_nhds hz)
  have hg' := hg.differentiableAt (by simp)
  have hf (a : H) : DifferentiableAt ℝ (fun x=>fderiv ℝ g x a) z :=
    ((hg.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hfd (a b : H) :
      fderiv ℝ (fun x=>fderiv ℝ g x a) z b = B b a := by
    have hh := ((hg.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt.clm_apply
      (hasFDerivAt_const a z)
    have hh' := congrArg (fun L : H→L[ℝ]ℂ=>L b) hh.fderiv
    simpa [B] using hh'
  have hsym (a b : H) : B a b=B b a := by
    have hh : ∀ᶠ y in 𝓝 z, HasFDerivAt g (fderiv ℝ g y) y := by
      filter_upwards [p.openB.mem_nhds hz] with y hy
      exact ((packetBaseCoord_real_smooth p).contDiffAt (p.openB.mem_nhds hy)).differentiableAt (by simp) |>.hasFDerivAt
    exact second_derivative_symmetric_of_eventually hh ((hg.fderiv_right (m:=∞) (by simp)).differentiableAt (by simp)).hasFDerivAt a b
  have hD := (density_smooth p.kind).differentiable (by simp) (g z)
  have hterm (a b c : H) :
      fderiv ℝ (fun x=>packetBeta p x b c) z a =
       fderiv ℝ D (g z) (A a)*area (A b) (A c) + D (g z)*(area (B a b) (A c)+area (A b) (B a c)) := by
    have he : (fun x=>packetBeta p x b c) =ᶠ[𝓝 z]
      (fun x=>D (g x)*area (fderiv ℝ g x b) (fderiv ℝ g x c)) := by
      filter_upwards [p.openB.mem_nhds hz] with x hx
      rw [packetBeta_formula,packetBaseD_real p x hx b,packetBaseD_real p x hx c]
    have hDensity := hD.hasFDerivAt.comp z hg'.hasFDerivAt
    have hArea := (area_chain_differentiable _ _ z (hf b) (hf c)).hasFDerivAt
    rw [(hDensity.mul hArea).congr_of_eventuallyEq he |>.fderiv]
    have harea := area_chain_deriv (fun x=>fderiv ℝ g x b) (fun x=>fderiv ℝ g x c) z a (hf b) (hf c)
    simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul,ContinuousLinearMap.comp_apply]
    rw [harea,hfd b a,hfd c a]
    change D (g z)*(area (B a b) (A c)+area (A b) (B a c)) +
      area (A b) (A c)*fderiv ℝ D (g z) (A a)=_
    ring
  rw [hterm u v w,hterm v w u,hterm w u v]
  have hcyc := beta_cyclic_density (fderiv ℝ D (g z)) (A u) (A v) (A w)
  rw [hsym v u,hsym w u,hsym w v]
  unfold area at *
  linear_combination hcyc

#print axioms packetBeta_closed
end ThomasYauDeform
