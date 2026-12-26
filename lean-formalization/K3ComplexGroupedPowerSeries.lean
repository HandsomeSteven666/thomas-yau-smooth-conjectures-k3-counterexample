import K3ComplexBivariateMultilinear
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Topology.Algebra.InfiniteSum.Constructions
noncomputable section
open scoped ContDiff Topology Manifold BigOperators NNReal ENNReal
open Set Filter Function Topology Metric ThomasYauAtlas Finset
namespace ThomasYauDeform

def homogeneousSlot (k m : ℕ) (i : Fin k) : H →L[ℂ] ℂ :=
  if i.val < m then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

def homogeneousMonomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k m : ℕ) (c : F) : ContinuousMultilinearMap ℂ (fun _ : Fin k => H) F :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin k) c).compContinuousLinearMap (homogeneousSlot k m)

theorem homogeneous_monomial_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k m n : ℕ) (hk : m+n=k) (c : F) : ‖homogeneousMonomial k m c‖≤‖c‖ := by
  subst k
  exact bivariate_monomial_norm_le m n c

theorem homogeneous_monomial_diag {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (k m n : ℕ) (hk : m+n=k) (c : F) (x : H) :
    homogeneousMonomial k m c (fun _=>x)=(x.1^m*x.2^n) • c := by
  subst k
  exact bivariate_monomial_diag m n c x

def cauchyGroupedSeries {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H → F) (a b : ℂ) (R S : ℝ) : FormalMultilinearSeries ℂ H F :=
  fun k => ∑ mn ∈ Finset.antidiagonal k,
    homogeneousMonomial k mn.1 (doubleCauchyCoefficient f a b R S mn.1 mn.2)

theorem cauchy_grouped_diag {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H → F) (a b : ℂ) (R S : ℝ) (k : ℕ) (x : H) :
    cauchyGroupedSeries f a b R S k (fun _=>x)=
      ∑ mn ∈ Finset.antidiagonal k,
        (x.1^mn.1*x.2^mn.2) • doubleCauchyCoefficient f a b R S mn.1 mn.2 := by
  simp only [cauchyGroupedSeries,ContinuousMultilinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro mn hm
  exact homogeneous_monomial_diag k mn.1 mn.2 (Finset.mem_antidiagonal.mp hm) _ x

-- Exact regrouping by total degree independently of any coefficient formula.
theorem hasSum_antidiagonal_grouped {F : Type*} [NormedAddCommGroup F]
    (g : ℕ × ℕ → F) (v : F) (h : HasSum g v) :
    HasSum (fun k => ∑ mn ∈ Finset.antidiagonal k, g mn) v := by
  have hs : HasSum (fun x : Σ k : ℕ, Finset.antidiagonal k => g x.2) v :=
    Finset.sigmaAntidiagonalEquivProd.hasSum_iff.mpr h
  apply hs.sigma
  intro k
  rw [← Finset.sum_finset_coe]
  exact hasSum_fintype _

#print axioms cauchy_grouped_diag
#print axioms hasSum_antidiagonal_grouped
end ThomasYauDeform
noncomputable section
open scoped ContDiff Topology Manifold BigOperators NNReal ENNReal
open Set Filter Function Topology Metric ThomasYauAtlas Finset
namespace ThomasYauDeform

theorem cauchy_grouped_norm_equal_radius {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H → F) (a b : ℂ) (R B : ℝ) (hR : 0<R)
    (hB : ∀ z∈sphere a R, ∀ t∈sphere b R, ‖f (z,t)‖≤B) (k : ℕ) :
    ‖cauchyGroupedSeries f a b R R k‖ ≤ (k+1:ℝ)*B*(R^k)⁻¹ := by
  unfold cauchyGroupedSeries
  calc
    _ ≤ ∑ mn ∈ Finset.antidiagonal k,
      ‖homogeneousMonomial k mn.1 (doubleCauchyCoefficient f a b R R mn.1 mn.2)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ mn ∈ Finset.antidiagonal k, B*(R^k)⁻¹ := by
      apply Finset.sum_le_sum
      intro mn hm
      have hmn := Finset.mem_antidiagonal.mp hm
      apply (homogeneous_monomial_norm_le k mn.1 mn.2 hmn _).trans
      have h := double_cauchy_coefficient_bound f a b R R B mn.1 mn.2 hR hR hB
      calc
        _ ≤ B*(R^mn.1)⁻¹*(R^mn.2)⁻¹ := h
        _ = B*(R^k)⁻¹ := by rw [← hmn,pow_add,mul_inv_rev]; ring
    _ = _ := by simp [Finset.Nat.card_antidiagonal]; ring

theorem nat_succ_le_pow_two (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

theorem cauchy_grouped_radius {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H → F) (a b : ℂ) (R : ℝ≥0) (B : ℝ) (hR : 0<R) (hB0 : 0≤B)
    (hB : ∀ z∈sphere a R, ∀ t∈sphere b R, ‖f (z,t)‖≤B) :
    ((R/2 : ℝ≥0):ℝ≥0∞) ≤ (cauchyGroupedSeries f a b R R).radius := by
  apply FormalMultilinearSeries.le_radius_of_bound _ B
  intro k
  have hR' : 0<(R:ℝ) := hR
  have htwo : (k+1:ℝ) ≤ 2^k := by exact_mod_cast nat_succ_le_pow_two k
  have hpow : 0<(2:ℝ)^k := by positivity
  calc
    _ ≤ ((k+1:ℝ)*B*((R:ℝ)^k)⁻¹)*((R/2:ℝ≥0):ℝ)^k :=
      mul_le_mul_of_nonneg_right (cauchy_grouped_norm_equal_radius f a b R B hR' hB k) (by positivity)
    _ = (k+1:ℝ)*B / 2^k := by
      simp only [NNReal.coe_div,NNReal.coe_ofNat,div_pow]
      field_simp [hR'.ne'] <;> ring
    _ ≤ B := (div_le_iff₀ hpow).mpr (by nlinarith [mul_le_mul_of_nonneg_right htwo hB0])

#print axioms cauchy_grouped_radius
end ThomasYauDeform
