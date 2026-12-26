import K3DeformAtlasTransition
import K3DeformGlobalCover
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCompact
namespace ThomasYauDeform

-- The real derivative is continuous and the complex derivative exists.
-- Restriction of scalars is an embedding of continuous linear maps,
-- so continuity lifts back to the actual complex derivative.
theorem complex_C1_of_real_C1 (f : H→H) (U : Set H) (hU : IsOpen U)
    (hr : ContDiffOn ℝ 1 f U) (hc : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ 1 f U := by
  rw [show (1:WithTop ℕ∞)=0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hc,by simp,contDiffOn_zero.mpr ?_⟩
  have hreal := hr.continuousOn_fderiv_of_isOpen hU (by norm_num)
  let R : (H→L[ℂ]H)→(H→L[ℝ]H) := ContinuousLinearMap.restrictScalars ℝ
  have hEmb : IsEmbedding R := ContinuousLinearMap.isEmbedding_restrictScalars ℝ
  apply hEmb.continuousOn_iff.mpr
  apply hreal.congr
  intro x hx
  exact (((hc x hx).differentiableAt (hU.mem_nhds hx)).fderiv_restrictScalars ℝ).symm

theorem deformed_transition_complex_C1 (k : ℂ) (a b : DeformedPacket k) :
    ContDiffOn ℂ 1 (a.chart.symm ≫ₕ b.chart) (a.chart.symm ≫ₕ b.chart).source :=
  complex_C1_of_real_C1 _ _ (a.chart.symm ≫ₕ b.chart).open_source
    (deformed_transition_real_C1 k a b) (deformed_transition_holomorphic k a b)

def actualDeformedChartedSpace (k : ℂ) (hk : k≠0) : ChartedSpace H Model where
  atlas := range (DeformedPacket.chart (k:=k))
  chartAt m := (Classical.choose (deformed_packet_global_cover k hk m)).chart
  mem_chart_source m := Classical.choose_spec (deformed_packet_global_cover k hk m)
  chart_mem_atlas m := ⟨Classical.choose (deformed_packet_global_cover k hk m),rfl⟩

theorem actualDeformedComplexManifold (k : ℂ) (hk : k≠0) :
    letI : ChartedSpace H Model := actualDeformedChartedSpace k hk
    IsManifold (𝓘(ℂ,H)) 1 Model := by
  letI : ChartedSpace H Model := actualDeformedChartedSpace k hk
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  simpa using deformed_transition_complex_C1 k a b

#print axioms actualDeformedChartedSpace
#print axioms actualDeformedComplexManifold
end ThomasYauDeform
