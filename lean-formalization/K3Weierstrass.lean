import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.FieldTheory.Separable
import Mathlib.Tactic

noncomputable section
namespace ThomasYauK3Model
open Polynomial

-- Explicit choice of the section of O(12) in the manuscript.
def bPoly : Polynomial ℂ := X^12-C 1
def b (t : ℂ) := t^12-1
def bInfinity (s : ℂ) := 1-s^12

theorem bPoly_separable : bPoly.Separable := by
  unfold bPoly
  exact Polynomial.separable_X_pow_sub_C 1 (by norm_num) one_ne_zero

theorem bPoly_degree : bPoly.natDegree=12 := by
  exact Polynomial.natDegree_X_pow_sub_C

theorem twelve_distinct_roots : bPoly.roots.toFinset.card=12 := by
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots bPoly_separable)]
  have h := Polynomial.natDegree_eq_card_roots (IsAlgClosed.splits bPoly)
  rw [Polynomial.map_id] at h
  exact h.symm.trans bPoly_degree

theorem b_eval (t : ℂ) : bPoly.eval t=b t := by simp [bPoly,b]

theorem root_iff (t : ℂ) : t∈bPoly.roots.toFinset ↔ b t=0 := by
  have hne : bPoly≠0 := by intro h; have hd := bPoly_degree; rw [h,Polynomial.natDegree_zero] at hd; norm_num at hd
  simp [Polynomial.mem_roots hne,b_eval]

theorem root_nonzero (t : ℂ) (h : b t=0) : t≠0 := by
  intro he
  simp [b,he] at h

theorem b_derivative (t : ℂ) : HasDerivAt b (12*t^11) t := by
  unfold b
  simpa using ((hasDerivAt_id t).pow 12).sub_const (1:ℂ)

theorem b_simple_zero (t : ℂ) (h : b t=0) : 12*t^11≠0 := by
  exact mul_ne_zero (by norm_num) (pow_ne_zero _ (root_nonzero t h))

theorem bInfinity_derivative (s : ℂ) : HasDerivAt bInfinity (-(12*s^11)) s := by
  unfold bInfinity
  simpa using (hasDerivAt_const s (1:ℂ)).sub ((hasDerivAt_id s).pow 12)

theorem bInfinity_simple_zero (s : ℂ) (h : bInfinity s=0) : -(12*s^11)≠0 := by
  have hs : s≠0 := by intro he; simp [bInfinity,he] at h
  exact neg_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hs))

theorem bInfinity_nonzero_at_origin : bInfinity 0≠0 := by simp [bInfinity]

-- Actual base-chart transition t=1/s with relative line bundle weights
-- X in O(4), Y in O(6).
theorem chart_transition (s : ℂ) (hs : s≠0) :
    s^12*b s⁻¹=bInfinity s := by
  unfold b bInfinity
  field_simp

theorem affine_transition (s x y : ℂ) (hs : s≠0) :
    y^2=x^3+b s⁻¹ ↔ (s^6*y)^2=(s^4*x)^3+bInfinity s := by
  rw [←chart_transition s hs,mul_pow,mul_pow]
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    apply mul_left_cancel₀ (pow_ne_zero 12 hs)
    linear_combination h

-- No critical point of the actual smooth total affine equation in either chart.
theorem affine_total_gradient (t x y : ℂ) (h : y^2=x^3+b t) :
    (2*y≠0) ∨ (-3*x^2≠0) ∨ (-(12*t^11)≠0) := by
  by_cases hy : y=0
  · by_cases hx : x=0
    · right; right
      apply neg_ne_zero.mpr
      apply b_simple_zero
      simpa [hx,hy] using h.symm
    · right; left
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  · left
    exact mul_ne_zero (by norm_num) hy

theorem infinity_chart_total_gradient (s x y : ℂ) (h : y^2=x^3+bInfinity s) :
    (2*y≠0) ∨ (-3*x^2≠0) ∨ (12*s^11≠0) := by
  by_cases hy : y=0
  · by_cases hx : x=0
    · right; right
      have hb : bInfinity s=0 := by simpa [hx,hy] using h.symm
      exact neg_ne_zero.mp (bInfinity_simple_zero s hb)
    · right; left
      exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx)
  · left
    exact mul_ne_zero (by norm_num) hy

end ThomasYauK3Model
end
#print axioms ThomasYauK3Model.twelve_distinct_roots
#print axioms ThomasYauK3Model.root_iff
#print axioms ThomasYauK3Model.affine_transition
#print axioms ThomasYauK3Model.affine_total_gradient
#print axioms ThomasYauK3Model.infinity_chart_total_gradient
