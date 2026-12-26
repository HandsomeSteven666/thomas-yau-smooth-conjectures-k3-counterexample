import K3DeformRegularFibreChart
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

theorem vertical_wedge_zero (L : H→L[ℂ]ℂ) (hL : Surjective L)
    (u v : H) (hu : L u=0) (hv : L v=0) : wedge u v=0 := by
  have hnon : L (1,0)≠0 ∨ L (0,1)≠0 := by
    by_contra h
    push_neg at h
    obtain ⟨w,hw⟩ := hL 1
    rw [pair_linear_scalar_expand,h.1,h.2] at hw
    simp at hw
  rw [pair_linear_scalar_expand] at hu hv
  rcases hnon with ha|hb
  · apply (mul_eq_zero.mp (show L (1,0)*wedge u v=0 from ?_)).resolve_left ha
    unfold wedge
    linear_combination v.2*hu-u.2*hv
  · apply (mul_eq_zero.mp (show L (0,1)*wedge u v=0 from ?_)).resolve_left hb
    unfold wedge
    linear_combination u.1*hv-v.1*hu

theorem actual_fibre_complex_form_zero (k : ℂ) (p : Packet) (z u v : H)
    (hS : Surjective (packetBaseD p z)) (hu : packetBaseD p z u=0) (hv : packetBaseD p z v=0) :
    deformedOmega k p z u v=0 := by
  unfold deformedOmega
  rw [packetOmega_coefficient,packetBeta_formula,vertical_wedge_zero _ hS _ _ hu hv,hu,hv]
  simp [area]

theorem actual_fibre_tangent_invariant (k : ℂ) (p : Packet) (z u : H)
    (hu : packetBaseD p z u=0) : packetBaseD p z (packetI k p z u)=0 := by
  rw [packetI_base_complex,hu,mul_zero]

-- Every nonzero real symplectic rotation of the actual complex form
-- has the same vertical real Lagrangian tangent plane.
theorem actual_rotated_regular_fibre_lagrangian (k : ℂ) (hk : k≠0) (c : ℂ) (hc : c≠0)
    (p : Packet) (z w : H) (hz : z∈p.B) (hS : Surjective (packetBaseD p z)) :
    (∀ v : H, packetBaseD p z v=0 → (c*deformedOmega k p z w v).re=0) ↔ packetBaseD p z w=0 := by
  constructor
  · intro h
    by_contra hn
    let L := packetBaseD p z
    obtain ⟨v,hv,hw⟩ := base_kernel_partner L w
    let a := (c*coefficient k p z*L w)⁻¹
    have ha : c*coefficient k p z*L w≠0 := mul_ne_zero (mul_ne_zero hc (coefficient_ne_zero k hk p z hz)) hn
    have hL : L (a • v)=0 := by rw [map_smul,hv,smul_zero]
    have hW : wedge w (a • v)=a*wedge w v := by simp [wedge]; ring
    have hσ : c*deformedOmega k p z w (a • v)=1 := by
      unfold deformedOmega
      rw [packetOmega_coefficient,packetBeta_formula,hW,hw]
      change c*(coefficient k p z*(a*L w)+
        ((Real.sqrt 3*(density p.kind (packetBaseCoord p z)*area (L w) (L (a • v))):ℝ):ℂ))=1
      rw [hL]
      have hA : area (L w) 0=0 := by simp [area]
      rw [hA]
      simp only [mul_zero,Complex.ofReal_zero,add_zero]
      change c*(coefficient k p z*((c*coefficient k p z*L w)⁻¹*L w))=1
      calc
        _ = (c*coefficient k p z*L w)⁻¹*(c*coefficient k p z*L w) := by ring
        _ = 1 := inv_mul_cancel₀ ha
    have hbad := h (a • v) hL
    rw [hσ,Complex.one_re] at hbad
    norm_num at hbad
  · intro hw v hv
    rw [actual_fibre_complex_form_zero k p z w v hS hw hv,mul_zero,Complex.zero_re]

theorem actual_regular_fibre_lagrangian (k : ℂ) (hk : k≠0) (p : Packet) (z w : H)
    (hz : z∈p.B) (hS : Surjective (packetBaseD p z)) :
    (∀ v : H, packetBaseD p z v=0 → (deformedOmega k p z w v).re=0) ↔ packetBaseD p z w=0 := by
  simpa using actual_rotated_regular_fibre_lagrangian k hk 1 one_ne_zero p z w hz hS

theorem actual_noncritical_fibre_lagrangian (k : ℂ) (hk : k≠0) (p : Packet) (z w : H)
    (hz : z∈p.B) (hcrit : (packetBaseCoord p z)^12≠1) :
    (∀ v : H, packetBaseD p z v=0 → (deformedOmega k p z w v).re=0) ↔ packetBaseD p z w=0 :=
  actual_regular_fibre_lagrangian k hk p z w hz (base_regular_of_not_critical_value p z hz hcrit)

#print axioms actual_fibre_complex_form_zero
#print axioms actual_rotated_regular_fibre_lagrangian
#print axioms actual_regular_fibre_lagrangian
end ThomasYauDeform
