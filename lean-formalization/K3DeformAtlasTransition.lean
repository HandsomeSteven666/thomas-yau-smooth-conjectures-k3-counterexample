import K3DeformPacketCharts
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

theorem decomposed_transition (k : ℂ) (a b : DeformedPacket k) :
    a.chart.symm ≫ₕ b.chart =
      (a.φ.symm ≫ₕ (a.p.chart.symm ≫ₕ b.p.chart)) ≫ₕ b.φ := by
  simp only [DeformedPacket.chart,PartialHomeomorph.trans_symm_eq_symm_trans_symm,
    PartialHomeomorph.trans_assoc]

theorem deformed_transition_real_C1 (k : ℂ) (a b : DeformedPacket k) :
    ContDiffOn ℝ 1 (a.chart.symm ≫ₕ b.chart) (a.chart.symm ≫ₕ b.chart).source := by
  rw [decomposed_transition]
  let C := a.p.chart.symm ≫ₕ b.p.chart
  have hC : ContDiffOn ℝ 1 C C.source := ((a.p.smooth_overlap b.p).restrict_scalars ℝ).of_le (by simp)
  have h₁ : ContDiffOn ℝ 1 (a.φ.symm ≫ₕ C) (a.φ.symm ≫ₕ C).source :=
    hC.comp (a.backwardC1.mono fun _ hx=>hx.1) (fun _ hx=>hx.2)
  exact b.forwardC1.comp (h₁.mono fun _ hx=>hx.1) (fun _ hx=>hx.2)

theorem actual_deformed_transition_wedge (k : ℂ) (a b : DeformedPacket k) (z : H)
    (hz : z∈(a.chart.symm ≫ₕ b.chart).source) :
    ∃ c : ℂ, c≠0 ∧ ∀ u v : H,
      wedge (fderiv ℝ (a.chart.symm ≫ₕ b.chart) z u)
        (fderiv ℝ (a.chart.symm ≫ₕ b.chart) z v)=c*wedge u v := by
  let C := a.p.chart.symm ≫ₕ b.p.chart
  let T := (a.φ.symm ≫ₕ C) ≫ₕ b.φ
  have hT : a.chart.symm ≫ₕ b.chart=T := decomposed_transition k a b
  rw [hT] at hz ⊢
  let x := a.φ.symm z
  let y := C x
  have hza : z∈a.φ.target := hz.1.1
  have hxa : x∈a.φ.source := a.φ.map_target hza
  have hxC : x∈C.source := hz.1.2
  have hyb : y∈b.φ.source := hz.2
  have hA := (a.backwardC1.contDiffAt (a.φ.open_target.mem_nhds hza)).differentiableAt (by norm_num)
  have hAi := (a.forwardC1.contDiffAt (a.φ.open_source.mem_nhds hxa)).differentiableAt (by norm_num)
  have hC := ((a.p.smooth_overlap b.p).contDiffAt (C.open_source.mem_nhds hxC)).differentiableAt (by simp)
  have hB := (b.forwardC1.contDiffAt (b.φ.open_source.mem_nhds hyb)).differentiableAt (by norm_num)
  let A := fderiv ℝ a.φ.symm z
  let D := fderiv ℂ C x
  let B := fderiv ℝ b.φ y
  have hder : fderiv ℝ T z=B.comp ((D.restrictScalars ℝ).comp A) := by
    exact (hB.hasFDerivAt.comp z ((hC.hasFDerivAt.restrictScalars ℝ).comp z hA.hasFDerivAt)).fderiv
  have ha : ∀ u v : H, deformedOmega k a.p x (A u) (A v)=a.scale x*wedge u v := by
    intro u v
    rw [a.normal x hxa]
    have hu := inverse_derivative_left a.φ.symm z hza hA hAi u
    have hv := inverse_derivative_left a.φ.symm z hza hA hAi v
    change fderiv ℝ a.φ x (A u)=u at hu
    change fderiv ℝ a.φ x (A v)=v at hv
    rw [hu,hv]
  have hb : ∀ u v : H, deformedOmega k b.p y (D (A u)) (D (A v))=
      b.scale y*wedge (B (D (A u))) (B (D (A v))) :=
    fun u v=>b.normal y hyb _ _
  have hsA := a.scale_ne x hxa
  have hsB := b.scale_ne y hyb
  refine ⟨a.scale x / b.scale y,div_ne_zero hsA hsB,?_⟩
  intro u v
  have h := deformedOmega_compatible k a.p b.p x (A u) (A v) hxC
  change deformedOmega k b.p y (D (A u)) (D (A v))=deformedOmega k a.p x (A u) (A v) at h
  rw [ha u v,hb u v] at h
  rw [hder]
  change wedge (B (D (A u))) (B (D (A v)))=_
  apply (mul_left_cancel₀ hsB)
  rw [h]
  field_simp [hsB]

theorem deformed_transition_holomorphic (k : ℂ) (a b : DeformedPacket k) :
    DifferentiableOn ℂ (a.chart.symm ≫ₕ b.chart) (a.chart.symm ≫ₕ b.chart).source := by
  intro z hz
  obtain ⟨c,hc,hw⟩ := actual_deformed_transition_wedge k a b z hz
  have hd := ((deformed_transition_real_C1 k a b).contDiffAt
      ((a.chart.symm ≫ₕ b.chart).open_source.mem_nhds hz)).differentiableAt (by norm_num)
  exact (differentiable_complex_of_wedge _ z hd c hc hw).differentiableWithinAt

#print axioms deformed_transition_holomorphic
end ThomasYauDeform
