import K3ComplexDoubleRepresentation
import K3ComplexGroupedPowerSeries
noncomputable section
open scoped ContDiff Topology Manifold BigOperators NNReal ENNReal
open Set Filter Function Topology Metric ThomasYauAtlas ThomasYauCompact
namespace ThomasYauDeform

theorem complex_bivariate_power_series {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : H → F) (U : Set H) (hf : DifferentiableOn ℂ f U)
    (a b : ℂ) (R : ℝ≥0) (hR : 0<R) (B : ℝ) (hB0 : 0≤B)
    (hK : closedBall a R ×ˢ closedBall b R ⊆ U)
    (hB : ∀ z∈sphere a R, ∀ t∈sphere b R, ‖f (z,t)‖≤B) :
    HasFPowerSeriesOnBall f (cauchyGroupedSeries f a b R R) (a,b) ((R/2:ℝ≥0):ℝ≥0∞) := by
  refine ⟨cauchy_grouped_radius f a b R B hR hB0 hB, by positivity, ?_⟩
  intro w hw
  have hw' : ‖w‖ < ((R/2:ℝ≥0):ℝ) := by
    simpa only [← coe_nnnorm,mem_emetric_ball_zero_iff,NNReal.coe_lt_coe,enorm_lt_coe] using hw
  have hr : ((R/2:ℝ≥0):ℝ) < (R:ℝ) := by
    rw [NNReal.coe_div,NNReal.coe_ofNat]
    have h : 0<(R:ℝ) := hR
    linarith
  have h1 := (norm_fst_le w).trans_lt (hw'.trans hr)
  have h2 := (norm_snd_le w).trans_lt (hw'.trans hr)
  have h := double_cauchy_series_represents f U hf a b w.1 w.2 R R B hR hR h1 h2 hK hB
  have he := hasSum_antidiagonal_grouped _ _ h
  simpa only [cauchy_grouped_diag] using he

theorem complex_bivariate_analyticAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : H → F) (U : Set H) (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (x : H) (hx : x∈U) : AnalyticAt ℂ f x := by
  obtain ⟨R,hR,hK⟩ := nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  lift R to ℝ≥0 using hR.le
  have hK' : closedBall x.1 R ×ˢ closedBall x.2 R ⊆ U := by
    rw [closedBall_prod_same]
    exact hK
  have hcompact : IsCompact (closedBall x R) := isCompact_closedBall _ _
  obtain ⟨C,hC⟩ := hcompact.bddAbove_image ((hf.continuousOn.mono hK).norm)
  let B := max 0 C
  have hB : ∀ z∈sphere x.1 R, ∀ t∈sphere x.2 R, ‖f (z,t)‖≤B := by
    intro z hz t ht
    have hm : (z,t)∈closedBall x R := by
      rw [show x=(x.1,x.2) from rfl,← closedBall_prod_same]
      exact ⟨sphere_subset_closedBall hz,sphere_subset_closedBall ht⟩
    exact (hC ⟨(z,t),hm,rfl⟩).trans (le_max_right _ _)
  exact (complex_bivariate_power_series f U hf x.1 x.2 R hR B (le_max_left _ _) hK' hB).analyticAt

theorem deformed_transition_joint_analytic (k : ℂ) (a b : DeformedPacket k) :
    AnalyticOnNhd ℂ (a.chart.symm ≫ₕ b.chart) (a.chart.symm ≫ₕ b.chart).source :=
  fun x hx => complex_bivariate_analyticAt _ _ (a.chart.symm ≫ₕ b.chart).open_source
    (deformed_transition_holomorphic k a b) x hx

theorem actualDeformedAnalyticManifold (k : ℂ) (hk : k≠0) :
    letI : ChartedSpace H Model := actualDeformedChartedSpace k hk
    IsManifold (𝓘(ℂ,H)) ω Model := by
  letI : ChartedSpace H Model := actualDeformedChartedSpace k hk
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨a,rfl⟩ := he
  obtain ⟨b,rfl⟩ := he'
  simpa using (deformed_transition_joint_analytic k a b).contDiffOn_of_completeSpace (n:=ω)

#print axioms complex_bivariate_analyticAt
#print axioms actualDeformedAnalyticManifold
end ThomasYauDeform
