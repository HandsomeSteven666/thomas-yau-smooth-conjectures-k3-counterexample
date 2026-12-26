import K3DeformBaseClosed
import K3DeformExteriorSquare
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition
namespace ThomasYauDeform

theorem area_smooth : ContDiff ℝ ∞ (fun p : ℂ × ℂ =>area p.1 p.2) := by
  have hR : ContDiff ℝ ∞ (Complex.reCLM:ℂ→ℝ) := Complex.reCLM.contDiff
  have hI : ContDiff ℝ ∞ (Complex.imCLM:ℂ→ℝ) := Complex.imCLM.contDiff
  exact ((hR.comp contDiff_fst).mul (hI.comp contDiff_snd)).sub ((hI.comp contDiff_fst).mul (hR.comp contDiff_snd))

theorem packetBeta_smooth (p : Packet) (v w : H) :
    ContDiffOn ℝ ∞ (fun z=>packetBeta p z v w) p.B := by
  intro z hz
  have hi := (p.smoothι.contDiffAt (p.openB.mem_nhds hz))
  have hf := hi.fderiv_right (m:=∞) (by simp)
  have hv : ContDiffAt ℂ ∞ (fun x=>T (fderiv ℂ p.ι x v)) z :=
    T.contDiff.contDiffAt.comp z (hf.clm_apply contDiffAt_const)
  have hw : ContDiffAt ℂ ∞ (fun x=>T (fderiv ℂ p.ι x w)) z :=
    T.contDiff.contDiffAt.comp z (hf.clm_apply contDiffAt_const)
  have hd := (density_smooth p.kind).contDiffAt.comp z ((packetBaseCoord_real_smooth p).contDiffAt (p.openB.mem_nhds hz))
  have ha : ContDiffAt ℝ ∞ (fun x=>area (packetBaseD p x v) (packetBaseD p x w)) z :=
    area_smooth.contDiffAt.comp z ((hv.restrict_scalars (𝕜:=ℝ)).prodMk (hw.restrict_scalars (𝕜:=ℝ)))
  exact (hd.mul ha).contDiffWithinAt

theorem packet_deformed_real_smooth (k : ℂ) (p : Packet) (v w : H) :
    ContDiffOn ℝ ∞ (fun z=>(deformedOmega k p z v w).re) p.B := by
  have h₁ : ContDiffOn ℝ ∞ (fun z=>(packetOmega k p z v w).re) p.B :=
    Complex.reCLM.contDiff.comp_contDiffOn ((packetOmega_smooth k p v w).restrict_scalars (𝕜:=ℝ))
  have h₂ : ContDiffOn ℝ ∞ (fun z=>Real.sqrt 3*packetBeta p z v w) p.B := contDiff_const.contDiffOn.mul (packetBeta_smooth p v w)
  have hEq : (fun z=>(deformedOmega k p z v w).re)=(fun z=>(packetOmega k p z v w).re+Real.sqrt 3*packetBeta p z v w) := by
    funext x; simp [deformedOmega]
  rw [hEq]
  exact h₁.add h₂

theorem packet_deformed_real_derivative (k : ℂ) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>(deformedOmega k p x v w).re) z u=
    fderiv ℝ (fun x=>(packetOmega k p x v w).re) z u+Real.sqrt 3*fderiv ℝ (fun x=>packetBeta p x v w) z u := by
  have h₁ := ((Complex.reCLM.contDiff.comp_contDiffOn ((packetOmega_smooth k p v w).restrict_scalars (𝕜:=ℝ))).contDiffAt
    (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have h₂ := ((packetBeta_smooth p v w).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have hd := h₁.hasFDerivAt.add (h₂.hasFDerivAt.const_mul (Real.sqrt 3))
  have he : (fun x=>(deformedOmega k p x v w).re)=(fun x=>(packetOmega k p x v w).re+Real.sqrt 3*packetBeta p x v w) := by
    funext x; simp [deformedOmega]
  rw [he]
  change fderiv ℝ (fun x=>(Complex.reCLM ∘ fun z=>packetOmega k p z v w) x+Real.sqrt 3*packetBeta p x v w) z u=_
  rw [hd.fderiv]
  rfl

theorem packet_deformed_real_closed (k : ℂ) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>(deformedOmega k p x v w).re) z u+
    fderiv ℝ (fun x=>(deformedOmega k p x w u).re) z v+
    fderiv ℝ (fun x=>(deformedOmega k p x u v).re) z w=0 := by
  rw [packet_deformed_real_derivative k p z u v w hz,packet_deformed_real_derivative k p z v w u hz,
    packet_deformed_real_derivative k p z w u v hz]
  have h₁ := packet_real_closed k p z u v w hz
  have h₂ := packetBeta_closed p z u v w hz
  linear_combination h₁+Real.sqrt 3*h₂

#print axioms packet_deformed_real_smooth
#print axioms packet_deformed_real_closed
end ThomasYauDeform
