import K3ComplexCircleSum
import K3ComplexOneSeries
import K3ComplexInnerCoefficientContinuity
noncomputable section
open scoped ContDiff Topology Manifold NNReal ENNReal
open Set Filter Function Topology Metric ThomasYauAtlas
namespace ThomasYauDeform

theorem double_cauchy_series_represents {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : H → F) (U : Set H) (hf : DifferentiableOn ℂ f U)
    (a b u v : ℂ) (R S : ℝ≥0) (B : ℝ) (hR : 0<R) (hS : 0<S)
    (hu : ‖u‖ < R) (hv : ‖v‖ < S)
    (hK : closedBall a R ×ˢ closedBall b S ⊆ U)
    (hB : ∀ z∈sphere a R, ∀ t∈sphere b S, ‖f (z,t)‖≤B) :
    HasSum (fun mn : ℕ × ℕ => (u^mn.1*v^mn.2) • doubleCauchyCoefficient f a b R S mn.1 mn.2)
      (f (a+u,b+v)) := by
  have hR' : 0 < (R:ℝ) := hR
  have hS' : 0 < (S:ℝ) := hS
  have hcont : ContinuousOn f (sphere a R ×ˢ sphere b S) :=
    hf.continuousOn.mono (fun x hx=>hK ⟨sphere_subset_closedBall hx.1,sphere_subset_closedBall hx.2⟩)
  have hvK : b+v∈closedBall b S := by
    apply ball_subset_closedBall
    simpa [Metric.mem_ball,dist_eq_norm] using hv
  have houter := cauchy_coefficient_hasSum (fun z => f (z,b+v)) a u R hR
    (first_slice_differentiable f U hf _ _ (fun z hz=>hK ⟨hz,hvK⟩)) hu
  have hs : Summable (fun mn : ℕ × ℕ => (u^mn.1*v^mn.2) • doubleCauchyCoefficient f a b R S mn.1 mn.2) :=
    (double_cauchy_series_absolute f a b u v R S B hR' hS' hu hv hB).of_norm
  have hinner (m : ℕ) :
      HasSum (fun n => v^n • doubleCauchyCoefficient f a b R S m n)
        (cauchyCoefficient1 (fun z => f (z,b+v)) a R m) := by
    let g := fun (n:ℕ) (z:ℂ) => ((z-a)^(m+1))⁻¹ •
      (v^n • cauchyCoefficient1 (fun t=>f (z,t)) b S n)
    let G := fun z:ℂ => ((z-a)^(m+1))⁻¹ • f (z,b+v)
    have hgn (n : ℕ) : ContinuousOn (g n) (sphere a R) := by
      have hn : ∀ z∈sphere a R, (z-a)^(m+1) ≠ 0 := by
        intro z hz
        apply pow_ne_zero
        apply norm_ne_zero_iff.mp
        rw [← dist_eq_norm,show dist z a = R from hz]
        exact hR'.ne'
      exact ((continuous_id.sub continuous_const).continuousOn.pow _ |>.inv₀ hn).smul
        ((continuousOn_const).smul (inner_coefficient_continuous f a b R S hS' n hcont))
    let D : ℕ → ℝ := fun n => ((R:ℝ)^(m+1))⁻¹ * B * (‖v‖/S)^n
    have hD : Summable D :=
      (summable_geometric_of_lt_one (by positivity : 0≤‖v‖/(S:ℝ)) ((div_lt_one hS').mpr hv)).mul_left _
    have hgB (n : ℕ) (z : ℂ) (hz : z∈sphere a R) : ‖g n z‖≤D n := by
      have hn : ‖z-a‖=R := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
      dsimp [g,D]
      rw [norm_smul,norm_inv,norm_pow,hn,norm_smul,norm_pow]
      calc
        _ ≤ ((R:ℝ)^(m+1))⁻¹ * (‖v‖^n * (B*((S:ℝ)^n)⁻¹)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (cauchyCoefficient1_bound _ _ _ _ _ hS' (hB z hz)) (by positivity)) (by positivity)
        _ = _ := by rw [div_pow,div_eq_mul_inv]; ring
    have hgs (z : ℂ) (hz : z∈sphere a R) : HasSum (fun n => g n z) (G z) :=
      (cauchy_coefficient_hasSum (fun t=>f (z,t)) b v S hS
        (second_slice_differentiable f U hf _ _ (fun t ht=>hK ⟨sphere_subset_closedBall hz,ht⟩)) hv).const_smul _
    have hh := (circle_integral_hasSum_uniform g G a R hR' D hgn hD hgB hgs).const_smul
      ((2*Real.pi*Complex.I:ℂ)⁻¹)
    have he (n : ℕ) :
        ((2*Real.pi*Complex.I:ℂ)⁻¹) • circleIntegral (g n) a R =
          v^n • doubleCauchyCoefficient f a b R S m n := by
      have hp : g n = fun z => v^n • (((z-a)^(m+1))⁻¹ •
          cauchyCoefficient1 (fun t=>f (z,t)) b S n) := by
        funext z
        exact smul_comm _ _ _
      rw [hp,circleIntegral.integral_smul,smul_comm ((2*Real.pi*Complex.I:ℂ)⁻¹) (v^n)]
      rfl
    have he' : (fun n => ((2*Real.pi*Complex.I:ℂ)⁻¹) • circleIntegral (g n) a R) =
        (fun n => v^n • doubleCauchyCoefficient f a b R S m n) := funext he
    rw [← he']
    exact hh
  have hsum : (∑' mn : ℕ × ℕ, (u^mn.1*v^mn.2) • doubleCauchyCoefficient f a b R S mn.1 mn.2) =
      f (a+u,b+v) := by
    have ho := houter.tsum_eq
    dsimp at ho
    rw [hs.tsum_prod,← ho]
    congr 1
    ext m
    simpa only [mul_smul] using ((hinner m).const_smul (u^m)).tsum_eq
  rw [← hsum]
  exact hs.hasSum

#print axioms double_cauchy_series_represents
end ThomasYauDeform
