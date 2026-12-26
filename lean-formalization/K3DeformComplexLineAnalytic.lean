import K3DeformComplexChartedSpace
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCompact
namespace ThomasYauDeform

-- Genuine complex analyticity along every affine complex line.
-- This uses the pinned Mathlib scalar-domain Cauchy theorem, not the
-- stronger multivariable Hartogs theorem absent from this pin.
theorem analytic_on_complex_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : H→F) (U : Set H) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (x v : H) (hx : x∈U) :
    AnalyticAt ℂ (fun t : ℂ=>f (x+t • v)) 0 := by
  let L : ℂ→H := fun t=>x+t • v
  have hL : Differentiable ℂ L := (differentiable_const x).add (differentiable_id.smul (differentiable_const v))
  have hV : IsOpen (L ⁻¹' U) := hU.preimage hL.continuous
  have h0 : (0:ℂ)∈L ⁻¹' U := by change x+0 • v∈U; simpa using hx
  have hd : DifferentiableOn ℂ (f ∘ L) (L ⁻¹' U) :=
    hf.comp hL.differentiableOn (fun _ h=>h)
  exact hd.analyticAt (hV.mem_nhds h0)

theorem deformed_transition_line_analytic (k : ℂ) (a b : DeformedPacket k) (x v : H)
    (hx : x∈(a.chart.symm ≫ₕ b.chart).source) :
    AnalyticAt ℂ (fun t : ℂ=>(a.chart.symm ≫ₕ b.chart) (x+t • v)) 0 :=
  analytic_on_complex_line _ _ (a.chart.symm ≫ₕ b.chart).open_source
    (deformed_transition_holomorphic k a b) x v hx

#print axioms deformed_transition_line_analytic
end ThomasYauDeform
