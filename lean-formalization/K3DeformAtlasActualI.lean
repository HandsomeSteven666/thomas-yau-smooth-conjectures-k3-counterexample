import K3DeformComplexChartedSpace
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact
namespace ThomasYauDeform

-- The derivative of each genuine chart is onto.  This follows from the
-- actual local inverse, not from a formal pointwise model.
theorem deformed_chart_derivative_surj (k : ℂ) (a : DeformedPacket k) (x : H) (hx : x∈a.φ.source) :
    Surjective (fderiv ℝ a.φ x) := by
  have hx' := a.φ.map_source hx
  have hA := (a.forwardC1.contDiffAt (a.φ.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hB := (a.backwardC1.contDiffAt (a.φ.open_target.mem_nhds hx')).differentiableAt (by norm_num)
  have hA' : DifferentiableAt ℝ a.φ (a.φ.symm (a.φ x)) := by rwa [a.φ.left_inv hx]
  intro v
  refine ⟨fderiv ℝ a.φ.symm (a.φ x) v,?_⟩
  have h := inverse_derivative_left a.φ.symm (a.φ x) hx' hB hA' v
  rwa [a.φ.left_inv hx] at h

-- The complex structure of the new atlas is exactly the earlier
-- original, pointwise deformed tensor, not a new convenient tensor.
theorem actual_new_chart_integrates_packetI (k : ℂ) (hk : k≠0) (a : DeformedPacket k)
    (x : H) (hx : x∈a.φ.source) (u : H) :
    fderiv ℝ a.φ x (packetI k a.p x u)=Complex.I • fderiv ℝ a.φ x u := by
  let D := fderiv ℝ a.φ x
  let c := a.scale x
  have hc : c≠0 := a.scale_ne x hx
  have hs := deformed_chart_derivative_surj k a x hx
  have he (v : H) : wedge (D (packetI k a.p x u)) v=wedge (Complex.I • D u) v := by
    obtain ⟨w,rfl⟩ := hs v
    have h := packetI_type k hk a.p x u w (a.sourceB hx)
    rw [a.normal x hx,a.normal x hx] at h
    change c*wedge (D (packetI k a.p x u)) (D w)=Complex.I*(c*wedge (D u) (D w)) at h
    apply mul_left_cancel₀ hc
    rw [h]
    simp [wedge]
    ring
  have h₁ := he (0,1)
  have h₂ := he (1,0)
  simp [wedge] at h₁ h₂
  exact Prod.ext h₁ h₂

#print axioms actual_new_chart_integrates_packetI
end ThomasYauDeform
