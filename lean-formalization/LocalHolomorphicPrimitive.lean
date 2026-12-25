import GraphPeriodPotential
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.FormalMultilinearSeries
import Mathlib.Analysis.Complex.CauchyIntegral
open scoped Topology NNReal ENNReal
noncomputable section
open Set Metric
namespace ThomasYauPrimitive
def integratedSeries (p : FormalMultilinearSeries ℂ ℂ ℂ) (a z : ℂ) : ℂ :=
  ∑' n : ℕ, (p.coeff n / ((n:ℂ)+1))*(z-a)^(n+1)
theorem term_deriv (p : FormalMultilinearSeries ℂ ℂ ℂ) (a : ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (fun w => (p.coeff n / ((n:ℂ)+1))*(w-a)^(n+1)) ((z-a)^n*p.coeff n) z := by
  have h := ((hasDerivAt_id z).sub_const a).pow (n+1)
  have h' := h.const_mul (p.coeff n / ((n:ℂ)+1))
  convert h' using 1
  push_cast
  have hn : ((n:ℂ)+1)≠0 := by exact_mod_cast (Nat.succ_ne_zero n)
  field_simp
  ring
theorem integratedSeries_deriv {f : ℂ → ℂ} {a : ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p a R) (r : ℝ≥0)
    (hr : 0<r) (hR : (r:ℝ≥0∞)<R) (z : ℂ) (hz : z∈Metric.ball a (r:ℝ)) :
    HasDerivAt (integratedSeries p a) (f z) z := by
  have hsum : Summable (fun n : ℕ => ‖p n‖*(r:ℝ)^n) :=
    p.summable_norm_mul_pow (hR.trans_le hf.r_le)
  have hder := hasDerivAt_tsum_of_isPreconnected hsum isOpen_ball
    (convex_ball a (r:ℝ)).isPreconnected
    (fun n y _ => term_deriv p a n y)
    (fun n y hy => by
      have hy' : ‖y-a‖≤(r:ℝ) := le_of_lt (by simpa [Metric.mem_ball,dist_eq_norm] using hy)
      rw [norm_mul,norm_pow,← FormalMultilinearSeries.norm_apply_eq_norm_coef]
      rw [mul_comm]
      gcongr)
    (Metric.mem_ball_self (by exact_mod_cast hr) : a∈Metric.ball a (r:ℝ))
    (by simpa using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))) hz
  have hz' : z∈EMetric.ball a R := by
    apply EMetric.ball_subset_ball hR.le
    rw [Metric.emetric_ball_nnreal]
    exact hz
  have hs := (hf.hasSum_sub hz').tsum_eq
  simp only [FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at hs
  rw [← hs]
  exact hder
theorem analytic_local_primitive {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    ∃ r : ℝ, 0<r ∧ ∃ F : ℂ → ℂ, ∀ z∈Metric.ball a r, HasDerivAt F (f z) z := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨r,hr,hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr' : 0<r := by exact_mod_cast hr
  exact ⟨r,by exact_mod_cast hr',integratedSeries p a,fun z hz => integratedSeries_deriv hp r hr' hR z hz⟩
#print axioms term_deriv
#print axioms analytic_local_primitive
end ThomasYauPrimitive
end
