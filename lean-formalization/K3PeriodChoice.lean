import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Tactic

noncomputable section
open Set
namespace ThomasYauK3Period

def rotatedRe (z : ℂ) (a : ℝ) : ℝ := z.re*Real.cos a-z.im*Real.sin a

theorem rotatedRe_cos_arg (z : ℂ) (a : ℝ) :
    rotatedRe z a=‖z‖*Real.cos (a+z.arg) := by
  unfold rotatedRe
  rw [←Complex.norm_mul_cos_arg z,←Complex.norm_mul_sin_arg z,Real.cos_add]
  ring

theorem actual_complex_phase_re (z : ℂ) (a : ℝ) :
    (Complex.exp ((a:ℂ)*Complex.I)*z).re=rotatedRe z a := by
  rw [Complex.exp_mul_I]
  simp [rotatedRe,Complex.mul_re,Complex.mul_im,Complex.cos_ofReal_re,Complex.sin_ofReal_re]
  ring

def BadPhase (z : ℂ) (n : ℤ) : Set ℝ :=
  {a | rotatedRe z a+Real.sqrt 3*(n:ℝ)=0}

theorem nonzero_period_bad_countable (z : ℂ) (hz : z≠0) (n : ℤ) :
    (BadPhase z n).Countable := by
  by_cases he : (BadPhase z n).Nonempty
  · obtain ⟨a₀,ha₀⟩ := he
    have hnorm : ‖z‖≠0 := norm_ne_zero_iff.mpr hz
    have hcover : BadPhase z n ⊆
        range (fun k : ℤ => 2*(k:ℝ)*Real.pi+a₀) ∪
        range (fun k : ℤ => 2*(k:ℝ)*Real.pi-a₀-2*z.arg) := by
      intro a ha
      change rotatedRe z a+Real.sqrt 3*(n:ℝ)=0 at ha
      change rotatedRe z a₀+Real.sqrt 3*(n:ℝ)=0 at ha₀
      rw [rotatedRe_cos_arg] at ha ha₀
      have hc : Real.cos (a₀+z.arg)=Real.cos (a+z.arg) := by
        apply mul_left_cancel₀ hnorm
        linarith
      obtain ⟨k,hk|hk⟩ := Real.cos_eq_cos_iff.mp hc
      · left; exact ⟨k,by dsimp; linarith⟩
      · right; exact ⟨k,by dsimp; linarith⟩
    exact ((countable_range _).union (countable_range _)).mono hcover
  · rw [not_nonempty_iff_eq_empty.mp he]
    exact countable_empty

-- This is precisely the simultaneous period choice in the manuscript once
-- z gives initial complex periods and n the integral fibre pairing.
theorem actual_generic_initial_phase {β : Type*} [Countable β] (z : β→ℂ) (n : β→ℤ) :
    ∃ a∈Ioo (0:ℝ) (2*Real.pi), ∀ i, rotatedRe (z i) a+Real.sqrt 3*(n i:ℝ)=0 →
      z i=0 ∧ n i=0 := by
  let bad : β→Set ℝ := fun i => if z i=0 then ∅ else BadPhase (z i) (n i)
  have hbad (i : β) : (bad i).Countable := by
    unfold bad
    split_ifs with h
    · exact countable_empty
    · exact nonzero_period_bad_countable _ h _
  have hcount : (⋃ i, bad i).Countable := countable_iUnion hbad
  have hne : (Ioo (0:ℝ) (2*Real.pi)).Nonempty :=
    ⟨Real.pi,⟨Real.pi_pos,by linarith [Real.pi_pos]⟩⟩
  obtain ⟨a,ha,hnot⟩ := (hcount.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo hne
  refine ⟨a,ha,?_⟩
  intro i h
  have he : z i=0 := by
    by_contra hn
    apply hnot
    apply mem_iUnion.mpr
    exact ⟨i,by simp [bad,hn,BadPhase,h]⟩
  have hp : Real.sqrt 3*(n i:ℝ)=0 := by
    simpa [rotatedRe,he] using h
  exact ⟨he,by exact_mod_cast (mul_eq_zero.mp hp).resolve_left (Real.sqrt_pos.2 (by norm_num)).ne'⟩

end ThomasYauK3Period
end
#print axioms ThomasYauK3Period.actual_complex_phase_re
#print axioms ThomasYauK3Period.nonzero_period_bad_countable
#print axioms ThomasYauK3Period.actual_generic_initial_phase
