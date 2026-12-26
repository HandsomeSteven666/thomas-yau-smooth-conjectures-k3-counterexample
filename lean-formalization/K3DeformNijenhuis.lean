import K3DeformComplexClosed
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauAtlas
namespace ThomasYauDeform

def dI (k : ℂ) (p : Packet) (z a u : H) : H := fderiv ℝ (fun x=>packetI k p x u) z a

theorem sigmaCLM_derivative_eval (k : ℂ) (p : Packet) (z a u v : H) (hz : z∈p.B) :
    fderiv ℝ (fun x=>sigmaCLM k p x v) z a u=dsigma k p z a u v := by
  have hd := ((sigmaCLM_smooth k p v).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.clm_apply (hasFDerivAt_const u z)
  have h := congrArg (fun L : H→L[ℝ]ℂ=>L a) hh.fderiv
  change (fderiv ℝ (fun x=>deformedOmega k p x u v) z) a=_ at h
  simp only [ContinuousLinearMap.comp_zero,zero_add,ContinuousLinearMap.flip_apply] at h
  exact h.symm

theorem sigma_type_differential (k : ℂ) (hk : k≠0) (p : Packet) (z a u v : H) (hz : z∈p.B) :
    dsigma k p z a (packetI k p z u) v+deformedOmega k p z (dI k p z a u) v=
      Complex.I*dsigma k p z a u v := by
  have h₁ := ((sigmaCLM_smooth k p v).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have h₂ := ((packetI_smooth k hk p u).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have h₃ := ((deformed_complex_smooth k p u v).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have hL := h₁.hasFDerivAt.clm_apply h₂.hasFDerivAt
  have hR := h₃.hasFDerivAt.const_mul Complex.I
  have he : (fun x=>deformedOmega k p x (packetI k p x u) v) =ᶠ[𝓝 z]
      (fun x=>Complex.I*deformedOmega k p x u v) := by
    filter_upwards [p.openB.mem_nhds hz] with x hx
    exact packetI_type k hk p x u v hx
  have hL' : HasFDerivAt (fun x=>deformedOmega k p x (packetI k p x u) v) _ z := hL
  have heq := (hL'.congr_of_eventuallyEq he.symm).unique hR
  have hh := congrArg (fun L : H→L[ℝ]ℂ=>L a) heq
  change deformedOmega k p z (dI k p z a u) v+
    fderiv ℝ (fun x=>sigmaCLM k p x v) z a (packetI k p z u)=Complex.I*dsigma k p z a u v at hh
  rw [sigmaCLM_derivative_eval k p z a (packetI k p z u) v hz] at hh
  rwa [add_comm] at hh

theorem sigma_type_second (k : ℂ) (hk : k≠0) (p : Packet) (z u v : H) (hz : z∈p.B) :
    deformedOmega k p z u (packetI k p z v)=Complex.I*deformedOmega k p z u v := by
  rw [sigma_swap k p z (packetI k p z v) u,packetI_type k hk p z v u hz,sigma_swap k p z u v]
  ring

theorem dsigma_I_both (k : ℂ) (hk : k≠0) (p : Packet) (z a u v : H) (hz : z∈p.B) :
    dsigma k p z a (packetI k p z u) (packetI k p z v)=
      dsigma k p z a u v+Complex.I*(dsigma k p z a (packetI k p z u) v+dsigma k p z a u (packetI k p z v)) := by
  have h1 := sigma_type_differential k hk p z a u (packetI k p z v) hz
  have h2 := sigma_type_differential k hk p z a u v hz
  rw [sigma_type_second k hk p z (dI k p z a u) v hz] at h1
  linear_combination (norm := ring_nf) h1-Complex.I*h2
  simp [Complex.I_sq]

-- Standard coordinate tensor of a smooth almost complex structure on
-- constant real coordinate vector fields (with N_I convention).
def packetNijenhuis (k : ℂ) (p : Packet) (z u v : H) : H :=
  dI k p z (packetI k p z u) v-dI k p z (packetI k p z v) u
    -packetI k p z (dI k p z u v)+packetI k p z (dI k p z v u)

theorem sigma_Nijenhuis_zero (k : ℂ) (hk : k≠0) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    deformedOmega k p z (packetNijenhuis k p z u v) w=0 := by
  let J := packetI k p z
  have h1 := sigma_type_differential k hk p z (J u) v w hz
  have h2 := sigma_type_differential k hk p z (J v) u w hz
  have h3 := sigma_type_differential k hk p z u v w hz
  have h4 := sigma_type_differential k hk p z v u w hz
  have c1 := dsigma_closed k p z (J u) v w hz
  have c2 := dsigma_closed k p z (J v) u w hz
  have c3 := dsigma_closed k p z (J u) (J v) w hz
  have c4 := dsigma_closed k p z u v w hz
  have h5 := dsigma_I_both k hk p z w u v hz
  rw [dsigma_swap k p z v (J u) w] at c1
  rw [dsigma_swap k p z u (J v) w,dsigma_swap k p z w u (J v)] at c2
  rw [dsigma_swap k p z (J v) (J u) w] at c3
  rw [dsigma_swap k p z v u w] at c4
  unfold packetNijenhuis
  -- evaluate real-linear sigma in its first slot, then use type.
  have hsub (a b : H) : deformedOmega k p z (a-b) w=deformedOmega k p z a w-deformedOmega k p z b w := by
    change sigmaCLM k p z w (a-b)=sigmaCLM k p z w a-sigmaCLM k p z w b
    exact map_sub _ _ _
  rw [sigma_add_left,hsub,hsub,packetI_type k hk p z _ w hz,packetI_type k hk p z _ w hz]
  dsimp only [J] at h1 h2 c1 c2 c3
  linear_combination (norm := ring_nf) h1-h2-Complex.I*h3+Complex.I*h4+Complex.I*c1-Complex.I*c2-c3+c4+h5
  simp [Complex.I_sq]

theorem actual_packet_Nijenhuis_zero (k : ℂ) (hk : k≠0) (p : Packet) (z u v : H) (hz : z∈p.B) :
    packetNijenhuis k p z u v=0 := by
  by_contra hn
  obtain ⟨w,hw⟩ := packet_deformed_real_nondegenerate k hk p z _ hz hn
  rw [sigma_Nijenhuis_zero k hk p z u v w hz,Complex.zero_re] at hw
  exact hw rfl

#print axioms sigma_type_differential
#print axioms actual_packet_Nijenhuis_zero
end ThomasYauDeform
