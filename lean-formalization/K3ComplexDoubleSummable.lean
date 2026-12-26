import K3ComplexDoubleCoefficients
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric
namespace ThomasYauDeform

theorem double_cauchy_series_absolute {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : (ℂ × ℂ) → F) (a b u v : ℂ) (R S B : ℝ)
    (hR : 0<R) (hS : 0<S) (hu : ‖u‖<R) (hv : ‖v‖<S)
    (hf : ∀ z∈sphere a R, ∀ t∈sphere b S, ‖f (z,t)‖≤B) :
    Summable (fun mn : (ℕ × ℕ) =>‖(u^mn.1*v^mn.2) • doubleCauchyCoefficient f a b R S mn.1 mn.2‖) := by
  have hr : ‖u‖/R<1 := (div_lt_one hR).mpr hu
  have hs : ‖v‖/S<1 := (div_lt_one hS).mpr hv
  have hr0 : 0≤‖u‖/R := by positivity
  have hs0 : 0≤‖v‖/S := by positivity
  have h1 : Summable (fun n : ℕ=>(‖u‖/R)^n) := summable_geometric_of_lt_one hr0 hr
  have h2 : Summable (fun n : ℕ=>(‖v‖/S)^n) := summable_geometric_of_lt_one hs0 hs
  have hsum : Summable (fun mn : (ℕ × ℕ) => B*((‖u‖/R)^mn.1*(‖v‖/S)^mn.2)) :=
    (h1.mul_of_nonneg h2 (fun _=>pow_nonneg hr0 _) (fun _=>pow_nonneg hs0 _)).mul_left B
  apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _) _ hsum
  intro mn
  rw [norm_smul,norm_mul,norm_pow,norm_pow]
  calc
    _ ≤ (‖u‖^mn.1*‖v‖^mn.2)*(B*(R^mn.1)⁻¹*(S^mn.2)⁻¹) :=
      mul_le_mul_of_nonneg_left (double_cauchy_coefficient_bound f a b R S B mn.1 mn.2 hR hS hf) (by positivity)
    _ = _ := by rw [div_pow,div_pow,div_eq_mul_inv,div_eq_mul_inv]; ring

#print axioms double_cauchy_series_absolute
end ThomasYauDeform
