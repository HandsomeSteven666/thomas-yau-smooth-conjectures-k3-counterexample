import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Set.Disjoint
import Mathlib.Tactic

/- Exact elementary lemmas from manuscript sections 2–6.
   NOT a proof of the original geometric conjecture.
   No external geometric claim introduced as an axiom. -/
namespace ThomasYauCore

theorem odd_sum_ne_orientation (a b r s : ℤ)
    (ha : a = 2 * r + 1) (hb : b = 2 * s + 1) :
    a + b ≠ 1 ∧ a + b ≠ -1 := by
  constructor <;> omega

theorem primitive_pair_ne_orientation (a b : ℤ)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    a + b ≠ 1 ∧ a + b ≠ -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

theorem charge_volume (a b : ℤ) (hsum : a + b = 1)
    (ha : a ≠ 0) (hb : b ≠ 0) : 3 ≤ |a| + |b| := by
  by_cases h : 0 ≤ a
  · have ha2 : 2 ≤ a := by omega
    have hbneg : b ≤ 0 := by omega
    rw [abs_of_nonneg h, abs_of_nonpos hbneg]
    omega
  · have haneg : a ≤ 0 := by omega
    have hbpos : 0 ≤ b := by omega
    rw [abs_of_nonpos haneg, abs_of_nonneg hbpos]
    omega

theorem local_period_root (B : ℝ → ℝ) (hc : ContinuousOn B (Set.Icc 0 1))
    (h₀ : B 0 < 0) (h₁ : 0 < B 1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, B c = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (B 0) (B 1) := ⟨le_of_lt h₀, le_of_lt h₁⟩
  obtain ⟨c, hc', hcz⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc hmem
  refine ⟨c, ⟨lt_of_le_of_ne hc'.1 ?_, lt_of_le_of_ne hc'.2 ?_⟩, hcz⟩
  · intro h
    subst c
    linarith
  · intro h
    subst c
    linarith

theorem cubic_simple_roots {K : Type*} [Field K] (a b c z : K)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hz : (z-a)*(z-b)*(z-c) = 0) :
    (z-b)*(z-c)+(z-a)*(z-c)+(z-a)*(z-b) ≠ 0 := by
  rcases mul_eq_zero.mp hz with hz | hz
  · rcases mul_eq_zero.mp hz with hz | hz
    · have e : z = a := sub_eq_zero.mp hz
      subst z
      simpa using mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr hac)
    · have e : z = b := sub_eq_zero.mp hz
      subst z
      simpa using mul_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr hbc)
  · have e : z = c := sub_eq_zero.mp hz
    subst z
    simpa using mul_ne_zero (sub_ne_zero.mpr (Ne.symm hac)) (sub_ne_zero.mpr (Ne.symm hbc))

/-- One relative class with positive J-area can exclude at most one angle. -/
theorem one_excluded_angle (A B x y : ℝ) (hA : 0 < A)
    (hx : x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (hy : y ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2))
    (ex : -A * Real.sin x + B * Real.cos x = 0)
    (ey : -A * Real.sin y + B * Real.cos y = 0) : x = y := by
  have tx : Real.tan x = B / A := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_eq_div_iff (ne_of_gt (Real.cos_pos_of_mem_Ioo hx)) (ne_of_gt hA)).2
    linarith
  have ty : Real.tan y = B / A := by
    rw [Real.tan_eq_sin_div_cos]
    apply (div_eq_div_iff (ne_of_gt (Real.cos_pos_of_mem_Ioo hy)) (ne_of_gt hA)).2
    linarith
  exact Real.strictMonoOn_tan.injOn hx hy (tx.trans ty.symm)

/-- Exact fixed-fibre separation step; no singular-fibre displacement theorem assumed. -/
theorem separated_close_family_disjoint {X : Type*} [PseudoMetricSpace X]
    (P C L : Set X) (d : ℝ) (hd : 0 < d)
    (hsep : ∀ x ∈ P, ∀ y ∈ C, d ≤ dist x y)
    (hnear : ∀ x ∈ L, ∃ y ∈ C, dist x y < d / 2) : Disjoint P L := by
  refine Set.disjoint_left.mpr ?_
  intro x hxP hxL
  obtain ⟨y, hy, hxy⟩ := hnear x hxL
  have h := hsep x hxP y hy
  linarith

end ThomasYauCore
#print axioms ThomasYauCore.odd_sum_ne_orientation
#print axioms ThomasYauCore.primitive_pair_ne_orientation
#print axioms ThomasYauCore.charge_volume
#print axioms ThomasYauCore.local_period_root
#print axioms ThomasYauCore.cubic_simple_roots
#print axioms ThomasYauCore.one_excluded_angle
#print axioms ThomasYauCore.separated_close_family_disjoint

