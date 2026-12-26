import K3ComplexDoubleSummable
noncomputable section
open scoped ContDiff Topology Manifold NNReal ENNReal
open Set Filter Function Topology Metric
namespace ThomasYauDeform

theorem cauchy_coefficient_series_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ → F) (a w : ℂ) (R : ℝ) (hR : 0≤R) (n : ℕ) :
    (cauchyPowerSeries f a R n fun _ => w) = w^n • cauchyCoefficient1 f a R n := by
  simp only [cauchyPowerSeries,ContinuousMultilinearMap.mkPiRing_apply,Fin.prod_const,cauchyCoefficient1]
  congr 2
  apply circleIntegral.integral_congr hR
  intro z hz
  change (z-a)⁻¹^n • (z-a)⁻¹ • f z = ((z-a)^(n+1))⁻¹ • f z
  rw [pow_succ,mul_inv_rev,← inv_pow,mul_smul]
  rw [smul_comm]

theorem cauchy_coefficient_hasSum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : ℂ → F) (a w : ℂ) (R : ℝ≥0) (hR : 0<R)
    (hf : DifferentiableOn ℂ f (closedBall a R)) (hw : ‖w‖ < R) :
    HasSum (fun n => w^n • cauchyCoefficient1 f a R n) (f (a+w)) := by
  have hh := hf.hasFPowerSeriesOnBall hR
  have hw' : w ∈ EMetric.ball 0 (R:ℝ≥0∞) := by
    simpa only [← coe_nnnorm,mem_emetric_ball_zero_iff,NNReal.coe_lt_coe,enorm_lt_coe] using hw
  have he : (fun n : ℕ => (cauchyPowerSeries f a R n fun _ => w)) =
      (fun n : ℕ => w^n • cauchyCoefficient1 f a R n) :=
    funext (fun n => cauchy_coefficient_series_apply f a w R R.2 n)
  rw [← he]
  exact hh.hasSum hw'

#print axioms cauchy_coefficient_hasSum
end ThomasYauDeform
