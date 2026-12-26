import K3ComplexDoubleCauchy
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric ThomasYauAtlas
namespace ThomasYauDeform

def cauchyCoefficient1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ→F) (a : ℂ) (R : ℝ) (n : ℕ) : F :=
  ((2*Real.pi*Complex.I:ℂ)⁻¹) • circleIntegral (fun z=>((z-a)^(n+1))⁻¹ • f z) a R

theorem cauchyCoefficient1_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : ℂ→F) (a : ℂ) (R B : ℝ) (n : ℕ) (hR : 0<R)
    (hf : ∀ z∈sphere a R, ‖f z‖≤B) :
    ‖cauchyCoefficient1 f a R n‖≤B*(R^n)⁻¹ := by
  have hbound : ∀ z∈sphere a R, ‖((z-a)^(n+1))⁻¹ • f z‖≤(R^(n+1))⁻¹*B := by
    intro z hz
    have hn : ‖z-a‖=R := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    rw [norm_smul,norm_inv,norm_pow,hn]
    exact mul_le_mul_of_nonneg_left (hf z hz) (inv_nonneg.mpr (pow_nonneg hR.le _))
  have hi := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbound
  unfold cauchyCoefficient1
  calc
    _ ≤ R*((R^(n+1))⁻¹*B) := hi
    _ = B*(R^n)⁻¹ := by
      rw [pow_succ]
      field_simp [hR.ne']
      <;> ring

def doubleCauchyCoefficient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H→F) (a b : ℂ) (R S : ℝ) (m n : ℕ) : F :=
    cauchyCoefficient1 (fun z=>cauchyCoefficient1 (fun t=>f (z,t)) b S n) a R m

theorem double_cauchy_coefficient_bound {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H→F) (a b : ℂ) (R S B : ℝ) (m n : ℕ) (hR : 0<R) (hS : 0<S)
    (hf : ∀ z∈sphere a R, ∀ t∈sphere b S, ‖f (z,t)‖≤B) :
    ‖doubleCauchyCoefficient f a b R S m n‖≤B*(R^m)⁻¹*(S^n)⁻¹ := by
  have hinner (z : ℂ) (hz : z∈sphere a R) :
      ‖cauchyCoefficient1 (fun t=>f (z,t)) b S n‖≤B*(S^n)⁻¹ :=
    cauchyCoefficient1_bound _ _ _ _ _ hS (hf z hz)
  have houter := cauchyCoefficient1_bound (fun z=>cauchyCoefficient1 (fun t=>f (z,t)) b S n)
    a R (B*(S^n)⁻¹) m hR hinner
  unfold doubleCauchyCoefficient
  calc
    _ ≤ B*(S^n)⁻¹*(R^m)⁻¹ := houter
    _ = _ := by ring

#print axioms double_cauchy_coefficient_bound
end ThomasYauDeform
