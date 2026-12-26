import K3DeformPacketBase
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

def packetBaseCoord (p : Packet) (z : H) : ℂ := (p.ι z).1
def packetBaseD (p : Packet) (z : H) : H→L[ℂ]ℂ := T.comp (fderiv ℂ p.ι z)

theorem packetBeta_formula (p : Packet) (z v w : H) :
    packetBeta p z v w=density p.kind (packetBaseCoord p z)*area (packetBaseD p z v) (packetBaseD p z w) := rfl

def deformedOmega (k : ℂ) (p : Packet) (z v w : H) : ℂ :=
    packetOmega k p z v w + ((Real.sqrt 3*packetBeta p z v w : ℝ):ℂ)

theorem deformedOmega_compatible (k : ℂ) (p q : Packet) (z v w : H)
    (hz : z∈(p.chart.symm ≫ₕ q.chart).source) :
    deformedOmega k q ((p.chart.symm ≫ₕ q.chart) z)
      (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z v) (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z w)=
    deformedOmega k p z v w := by
  unfold deformedOmega
  rw [all_packet_residue_compatible k p q z v w hz,all_packet_base_compatible p q z v w hz]

theorem coefficient_ne_zero (k : ℂ) (hk : k≠0) (p : Packet) (z : H) (hz : z∈p.B) :
    coefficient k p z≠0 := by
  intro h
  obtain ⟨w,hw⟩ := packet_real_nondegenerate k hk p z (1,0) hz (by simp)
  rw [packetOmega_coefficient,h,zero_mul,Complex.zero_re] at hw
  exact hw rfl

theorem base_kernel_partner (L : H→L[ℂ]ℂ) (v : H) :
    ∃ w : H, L w=0 ∧ wedge v w=L v := by
  refine ⟨(-L (0,1),L (1,0)),?_,?_⟩
  · rw [pair_linear_scalar_expand]
    ring
  · rw [pair_linear_scalar_expand L v]
    simp [wedge]
    ring

theorem packet_deformed_real_nondegenerate (k : ℂ) (hk : k≠0) (p : Packet) (z v : H)
    (hz : z∈p.B) (hv : v≠0) : ∃ w : H, (deformedOmega k p z v w).re≠0 := by
  let L := packetBaseD p z
  by_cases h : L v=0
  · obtain ⟨w,hw⟩ := packet_real_nondegenerate k hk p z v hz hv
    refine ⟨w,?_⟩
    unfold deformedOmega
    rw [packetBeta_formula]
    change (packetOmega k p z v w+((Real.sqrt 3*(density p.kind (packetBaseCoord p z)*area (L v) (L w)):ℝ):ℂ)).re≠0
    rw [h]
    simpa [area] using hw
  · obtain ⟨w,hw,homega⟩ := base_kernel_partner L v
    let a := (coefficient k p z*L v)⁻¹
    refine ⟨a • w,?_⟩
    have hL : L (a • w)=0 := by rw [map_smul,hw,smul_zero]
    have hW : wedge v (a • w)=a*wedge v w := by simp [wedge]; ring
    have ha : coefficient k p z*L v≠0 := mul_ne_zero (coefficient_ne_zero k hk p z hz) h
    have hΩ : packetOmega k p z v (a • w)=1 := by
      rw [packetOmega_coefficient,hW,homega]
      change coefficient k p z*((coefficient k p z*L v)⁻¹*L v)=1
      rw [mul_left_comm]
      exact inv_mul_cancel₀ ha
    unfold deformedOmega
    rw [hΩ,packetBeta_formula]
    change (1+((Real.sqrt 3*(density p.kind (packetBaseCoord p z)*area (L v) (L (a • w))):ℝ):ℂ)).re≠0
    rw [hL]
    simp [area]

theorem packet_deformed_alternating (k : ℂ) (p : Packet) (z v : H) :
    deformedOmega k p z v v=0 := by
  unfold deformedOmega
  rw [packetOmega_coefficient,packetBeta_formula]
  have harea : area (packetBaseD p z v) (packetBaseD p z v)=0 := by unfold area; ring
  simp [wedge,harea]

#print axioms deformedOmega_compatible
#print axioms packet_deformed_real_nondegenerate
#print axioms packet_deformed_alternating
end ThomasYauDeform
