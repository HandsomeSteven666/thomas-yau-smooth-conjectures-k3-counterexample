import InnerBoundary
import Mathlib.Data.Set.Card
noncomputable section
open Set Metric Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def scaledQ (c s : ℝ) (x : ℂ) : ℂ :=
  (x+(c:ℂ)*(s:ℂ)^2)*(x^2+(s:ℂ)^4)

def branchValues (c s : ℝ) : Set ℂ :=
  {-(c:ℂ)*(s:ℂ)^2,Complex.I*(s:ℂ)^2,-Complex.I*(s:ℂ)^2}

theorem scaledQ_zero (c s : ℝ) (x : ℂ) : scaledQ c s x=0 ↔ x∈branchValues c s := by
  have he : scaledQ c s x=
      (x+(c:ℂ)*(s:ℂ)^2)*(x-Complex.I*(s:ℂ)^2)*(x+Complex.I*(s:ℂ)^2) := by
    unfold scaledQ
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [he,mul_eq_zero,mul_eq_zero]
  simp only [branchValues,mem_insert_iff,mem_singleton_iff]
  constructor
  · rintro ((h|h)|h)
    · exact Or.inl (by linear_combination h)
    · exact Or.inr (Or.inl (sub_eq_zero.mp h))
    · exact Or.inr (Or.inr (by linear_combination h))
  · rintro (h|h|h)
    · exact Or.inl (Or.inl (by rw [h]; ring))
    · exact Or.inl (Or.inr (by rw [h]; ring))
    · exact Or.inr (by rw [h]; ring)

theorem branchValues_distinct (c s : ℝ) (hs : s≠0) :
    (-(c:ℂ)*(s:ℂ)^2≠Complex.I*(s:ℂ)^2) ∧
    (-(c:ℂ)*(s:ℂ)^2≠ -Complex.I*(s:ℂ)^2) ∧
    (Complex.I*(s:ℂ)^2≠ -Complex.I*(s:ℂ)^2) := by
  have hn : (s:ℂ)^2≠0 := pow_ne_zero _ (by exact_mod_cast hs)
  refine ⟨?_ ,?_ ,?_⟩ <;> intro h
  · have he := mul_right_cancel₀ hn h
    have h' := congrArg Complex.im he
    simp at h'
  · have he := mul_right_cancel₀ hn h
    have h' := congrArg Complex.im he
    simp at h'
  · have he := mul_right_cancel₀ hn h
    have h' := congrArg Complex.im he
    norm_num at h'

theorem branchValues_three (c s : ℝ) (hs : s≠0) : (branchValues c s).ncard=3 := by
  obtain ⟨h1,h2,h3⟩ := branchValues_distinct c s hs
  unfold branchValues
  have hnot : -(c:ℂ)*(s:ℂ)^2∉({Complex.I*(s:ℂ)^2,-Complex.I*(s:ℂ)^2}:Set ℂ) := by
    intro h; rcases (mem_insert_iff.mp h) with h|h
    · exact h1 h
    · exact h2 (mem_singleton_iff.mp h)
  rw [ncard_insert_of_not_mem hnot,ncard_pair h3]

theorem branchValues_inside (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1) (hs : s≠0)
    (hss : s^2≤r^2/4) (x : ℂ) (hx : x∈branchValues c s) : ‖x‖<r^2 := by
  have hs0 : 0<s^2 := sq_pos_of_ne_zero hs
  have h : s^2<r^2 := by linarith
  simp only [branchValues,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with hx|hx|hx <;> subst x
  · rw [norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact (mul_le_of_le_one_left hs0.le hc.2).trans_lt h
  · simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h
  · simpa [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs] using h

def yFibre (c s : ℝ) (x : ℂ) : Set ℂ := {y | y^2=scaledQ c s x}

theorem yFibre_pair (c s : ℝ) (x : ℂ) :
    yFibre c s x={root (scaledQ c s x),-root (scaledQ c s x)} := by
  ext y
  simp only [yFibre,mem_setOf_eq,mem_insert_iff,mem_singleton_iff]
  have hs := root_sq (scaledQ c s x)
  constructor
  · intro hh
    have he : (y-root (scaledQ c s x))*(y+root (scaledQ c s x))=0 := by linear_combination hh-hs
    rcases mul_eq_zero.mp he with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  · rintro (h|h)
    · rw [h,hs]
    · rw [h,neg_pow,show (-1:ℂ)^2=1 by norm_num,one_mul,hs]

theorem yFibre_card (c s : ℝ) (x : ℂ) :
    (yFibre c s x).ncard=if x∈branchValues c s then 1 else 2 := by
  rw [yFibre_pair]
  by_cases h : x∈branchValues c s
  · have hr : root (scaledQ c s x)=0 := pow_eq_zero (((root_sq _).trans ((scaledQ_zero c s x).mpr h)))
    rw [hr,neg_zero,insert_eq_of_mem (by simp),ncard_singleton,if_pos h]
  · have hr : root (scaledQ c s x)≠0 := by
      intro hz; apply h; apply (scaledQ_zero c s x).mp
      rw [← root_sq (scaledQ c s x),hz,zero_pow (by norm_num : 2≠0)]
    have hne : root (scaledQ c s x)≠ -root (scaledQ c s x) := by
      intro he; apply hr; linear_combination he/2
    rw [ncard_pair hne,if_neg h]

#print axioms branchValues_three
#print axioms branchValues_inside
#print axioms yFibre_card
end ThomasYauInner
