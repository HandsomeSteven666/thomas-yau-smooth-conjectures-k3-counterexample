import K3DeformFibreLagrangian
import K3DeformComplexClosed
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

def rotatedForm (c k : ℂ) (p : Packet) (z u v : H) : ℝ :=
    (c*deformedOmega k p z u v).re

theorem rotated_form_compatible (c k : ℂ) (p q : Packet) (z u v : H)
    (hz : z∈(p.chart.symm ≫ₕ q.chart).source) :
    rotatedForm c k q ((p.chart.symm ≫ₕ q.chart) z)
      (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z u) (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z v)=
    rotatedForm c k p z u v := by
  unfold rotatedForm
  rw [deformedOmega_compatible k p q z u v hz]

theorem rotated_form_smooth (c k : ℂ) (p : Packet) (u v : H) :
    ContDiffOn ℝ ∞ (fun z=>rotatedForm c k p z u v) p.B :=
  Complex.reCLM.contDiff.comp_contDiffOn (contDiff_const.contDiffOn.mul (deformed_complex_smooth k p u v))

theorem rotated_form_closed (c k : ℂ) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>rotatedForm c k p x v w) z u+
      fderiv ℝ (fun x=>rotatedForm c k p x w u) z v+
      fderiv ℝ (fun x=>rotatedForm c k p x u v) z w=0 := by
  have hD (a b d : H) : fderiv ℝ (fun x=>rotatedForm c k p x b d) z a=
      (c*dsigma k p z a b d).re := by
    have h := (deformed_complex_smooth k p b d).contDiffAt (p.openB.mem_nhds hz)
    have hd := (h.differentiableAt (by simp)).hasFDerivAt.const_mul c
    have hr := Complex.reCLM.hasFDerivAt.comp z hd
    exact congrArg (fun L : H→L[ℝ]ℝ=>L a) hr.fderiv
  rw [hD,hD,hD]
  have h := congrArg Complex.re (congrArg (fun x : ℂ=>c*x) (dsigma_closed k p z u v w hz))
  simpa only [mul_add,mul_zero,Complex.add_re,Complex.zero_re] using h

theorem rotated_form_alternating (c k : ℂ) (p : Packet) (z u : H) :
    rotatedForm c k p z u u=0 := by
  simp [rotatedForm,packet_deformed_alternating]

theorem rotated_form_nondegenerate (c k : ℂ) (hc : c≠0) (hk : k≠0)
    (p : Packet) (z u : H) (hz : z∈p.B) (hu : u≠0) :
    ∃ v : H, rotatedForm c k p z u v≠0 := by
  obtain ⟨v,hv⟩ := packet_deformed_real_nondegenerate k hk p z u hz hu
  by_contra! h
  have h₀ := h v
  have h₁ := h (packetI k p z v)
  have ht : deformedOmega k p z u (packetI k p z v)=
      Complex.I*deformedOmega k p z u v := by
    rw [sigma_swap k p z (packetI k p z v) u,packetI_type k hk p z v u hz,
      sigma_swap k p z u v]
    ring
  unfold rotatedForm at h₀ h₁
  rw [ht,show c*(Complex.I*deformedOmega k p z u v)=Complex.I*(c*deformedOmega k p z u v) by ring] at h₁
  have hi : (c*deformedOmega k p z u v).im=0 := by
    simpa only [Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,neg_eq_zero] using h₁
  have hz' : c*deformedOmega k p z u v=0 := Complex.ext h₀ hi
  have he := (mul_eq_zero.mp hz').resolve_left hc
  exact hv (by rw [he]; rfl)

#print axioms rotated_form_closed
#print axioms rotated_form_nondegenerate
end ThomasYauDeform
