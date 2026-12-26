import K3ResiduePacketSmooth
import K3ActualSmoothMovingFlow
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauResidueTransition

theorem pair_linear_expand (L : H→L[ℂ]E) (u : H) :
    L u=u.1 • L (1,0)+u.2 • L (0,1) := by
  rw [←map_smul,←map_smul,←map_add]
  congr 1
  simp

theorem vol_pair_wedge (L : H→L[ℂ]E) (n : E) (u v : H) :
    vol n (L u) (L v)=vol n (L (1,0)) (L (0,1))*wedge u v := by
  rw [pair_linear_expand L u,pair_linear_expand L v]
  simp [vol,wedge]
  ring

def coefficient (k : ℂ) (p : Packet) (z : H) : ℂ := packetOmega k p z (1,0) (0,1)

theorem packetOmega_coefficient (k : ℂ) (p : Packet) (z u v : H) :
    packetOmega k p z u v=coefficient k p z*wedge u v := by
  unfold coefficient packetOmega
  cases hp : p.kind <;> simp only [hp,omega,resW,resY] <;> rw [vol_pair_wedge] <;> ring

theorem coefficient_holomorphic (k : ℂ) (p : Packet) :
    ContDiffOn ℂ ∞ (coefficient k p) p.B := packetOmega_smooth k p _ _

theorem omega_real_deriv (k : ℂ) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>(packetOmega k p x v w).re) z u =
      (fderiv ℂ (coefficient k p) z u*wedge v w).re := by
  have hd := ((coefficient_holomorphic k p).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have hprod := hd.hasFDerivAt.mul_const (wedge v w)
  have hre := Complex.reCLM.hasFDerivAt.comp z (hprod.restrictScalars ℝ)
  have he : (fun x=>(packetOmega k p x v w).re) = (fun x=>(coefficient k p x*wedge v w).re) := by
    funext x
    rw [packetOmega_coefficient]
  rw [he]
  change fderiv ℝ (Complex.reCLM ∘ fun x=>coefficient k p x*wedge v w) z u=_
  rw [hre.fderiv]
  simp [mul_comm]

theorem pair_linear_scalar_expand (L : H→L[ℂ]ℂ) (u : H) :
    L u=u.1*L (1,0)+u.2*L (0,1) := by
  rw [←smul_eq_mul,←smul_eq_mul,←map_smul,←map_smul,←map_add]
  congr 1
  simp

theorem cyclic_linear_wedge_zero (L : H→L[ℂ]ℂ) (u v w : H) :
    L u*wedge v w + L v*wedge w u + L w*wedge u v=0 := by
  rw [pair_linear_scalar_expand L u,pair_linear_scalar_expand L v,pair_linear_scalar_expand L w]
  unfold wedge
  ring

-- Standard coordinate formula for exterior derivative of the actual real
-- two-form: the cyclic derivative sum on constant coordinate vector fields.
theorem packet_real_closed (k : ℂ) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>(packetOmega k p x v w).re) z u +
    fderiv ℝ (fun x=>(packetOmega k p x w u).re) z v +
    fderiv ℝ (fun x=>(packetOmega k p x u v).re) z w=0 := by
  rw [omega_real_deriv k p z u v w hz,omega_real_deriv k p z v w u hz,omega_real_deriv k p z w u v hz]
  have h := congrArg Complex.re (cyclic_linear_wedge_zero (fderiv ℂ (coefficient k p) z) u v w)
  simpa only [Complex.add_re,Complex.zero_re] using h

theorem packet_real_alternating (k : ℂ) (p : Packet) (z u : H) :
    (packetOmega k p z u u).re=0 := by
  rw [packetOmega_coefficient]
  simp [wedge]

#print axioms packetOmega_coefficient
#print axioms coefficient_holomorphic
#print axioms packet_real_closed
#print axioms packet_real_alternating
end ThomasYauResidueTransition
