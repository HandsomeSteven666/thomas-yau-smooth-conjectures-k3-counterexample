import K3DeformAlmostComplex
import K3DeformedHamiltonianFlow
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

theorem packetI_add (k : ℂ) (p : Packet) (z u v : H) :
    packetI k p z (u+v)=packetI k p z u+packetI k p z v := by
  simp [packetI,shear,add_smul,smul_add,Prod.ext_iff]
  constructor <;> ring

theorem packetI_real_smul (k : ℂ) (p : Packet) (z : H) (r : ℝ) (v : H) :
    packetI k p z (r • v)=r • packetI k p z v := by
  simp [packetI,shear,smul_add,Prod.ext_iff,Complex.real_smul,Complex.real_smul]
  constructor <;> ring

theorem packetI_base_complex (k : ℂ) (p : Packet) (z u : H) :
    packetBaseD p z (packetI k p z u)=Complex.I*packetBaseD p z u := by
  unfold packetI
  dsimp only
  rw [shear_base,map_smul,shear_base]
  rfl

theorem packetI_far_eq (k : ℂ) (p : Packet) (z u : H) (hz : z∈p.B)
    (hf : baseFar (p.chart.symm z)) :
    packetI k p z u=Complex.I • u := by
  obtain ⟨t,ht,hn⟩ := hf
  have h := density_zero_projection p.kind (p.chart.symm z) (p.A_domain (p.chart.map_target hz))
    t ht (by linarith [hn])
  rw [p.chart_inv_coord z hz] at h
  have h' : packetShearCoefficient k p z=0 := by
    unfold packetShearCoefficient shearCoefficient packetBaseCoord
    rw [h,mul_zero]
    simp
  simp [packetI,h',shear]

theorem packet_overlap_derivative_surjective (p q : Packet) (z : H)
    (hz : z∈(p.chart.symm ≫ₕ q.chart).source) : Surjective (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z) := by
  let C := p.chart.symm ≫ₕ q.chart
  have hq := C.map_source hz
  have hC := ((p.smooth_overlap q).contDiffAt (C.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hs : ContDiffOn ℂ ∞ C.symm C.target := by
    rw [PartialHomeomorph.trans_symm_eq_symm_trans_symm]
    exact q.smooth_overlap p
  have hCs := (hs.contDiffAt (C.open_target.mem_nhds hq)).differentiableAt (by simp)
  have hC' : HasFDerivAt C (fderiv ℂ C z) (C.symm (C z)) := by rw [C.left_inv hz]; exact hC.hasFDerivAt
  have h := hC'.comp (C z) hCs.hasFDerivAt
  have he : (C:H→H)∘C.symm =ᶠ[𝓝 (C z)] id := by
    filter_upwards [C.open_target.mem_nhds hq] with x hx
    exact C.right_inv hx
  have hid := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id (C z))
  intro v
  exact ⟨fderiv ℂ C.symm (C z) v,congrArg (fun L : H→L[ℂ]H=>L v) hid⟩

theorem packetI_actual_compatible (k : ℂ) (hk : k≠0) (p q : Packet) (z u : H)
    (hz : z∈(p.chart.symm ≫ₕ q.chart).source) :
    let C := p.chart.symm ≫ₕ q.chart
    fderiv ℂ C z (packetI k p z u)=packetI k q (C z) (fderiv ℂ C z u) := by
  let C := p.chart.symm ≫ₕ q.chart
  have hz' : z∈p.B := hz.1
  have hq : C z∈q.B := (C.map_source hz).1
  apply packetI_unique k hk q (C z) (fderiv ℂ C z u) _ hq
  intro w
  obtain ⟨v,rfl⟩ := packet_overlap_derivative_surjective p q z hz w
  rw [deformedOmega_compatible k p q z (packetI k p z u) v hz,
    deformedOmega_compatible k p q z u v hz,packetI_type k hk p z u v hz']

#print axioms packetI_add
#print axioms packetI_real_smul
#print axioms packetI_base_complex
#print axioms packetI_actual_compatible
end ThomasYauDeform
