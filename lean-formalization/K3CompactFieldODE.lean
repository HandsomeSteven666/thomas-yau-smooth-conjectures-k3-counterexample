import K3GlobalDarbouxField
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.Gronwall
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem compactSupport_norm_bound {E F : Type*} [TopologicalSpace E]
    [NormedAddCommGroup F] (f : E→F) (hf : Continuous f) (hk : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖≤C := by
  obtain ⟨B,hB⟩ := (hk.image hf.norm).bddAbove
  refine ⟨⟨max B 0,le_max_right _ _⟩,?_⟩
  intro x
  by_cases h : x∈tsupport f
  · exact (hB ⟨x,h,rfl⟩).trans (le_max_left _ _)
  · have hz : f x=0 := by
      by_contra hn
      exact h (subset_closure hn)
    rw [hz,norm_zero]
    exact le_max_right _ _

theorem compactSmoothField_uniform (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) :
    ∃ C L : ℝ≥0, (∀ t x, ‖V (t,x)‖≤C) ∧
      ∀ t, LipschitzWith L (fun x=>V (t,x)) := by
  obtain ⟨C,hC⟩ := compactSupport_norm_bound V hV.continuous hk
  have hD : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  have hkD : HasCompactSupport (fderiv ℝ V) := hk.fderiv ℝ
  obtain ⟨L,hL⟩ := compactSupport_norm_bound (fderiv ℝ V) hD hkD
  have hLip : LipschitzWith L V :=
    lipschitzWith_of_nnnorm_fderiv_le (hV.differentiable (by simp)) (fun p=>hL p)
  refine ⟨C,L,fun t x=>hC (t,x),?_⟩
  intro t
  have hinc : LipschitzWith 1 (fun x : P=>(t,x)) := LipschitzWith.prodMk_left t
  simpa using hLip.comp hinc

theorem compactSmoothField_exists_Icc (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (a b t : ℝ) (ht : t∈Icc a b) (x : P) :
    ∃ f : ℝ→P, f t=x ∧ ∀ s∈Icc a b, HasDerivWithinAt f (V (s,f s)) (Icc a b) s := by
  obtain ⟨C,L,hC,hL⟩ := compactSmoothField_uniform V hV hk
  let R := (C:ℝ)*max (b-t) (t-a)
  have hR : 0≤R := mul_nonneg C.property (le_max_of_le_left (sub_nonneg.mpr ht.2))
  have hpl : IsPicardLindelof (fun t x=>V (t,x)) a t b x L R C := {
    ht₀ := ht
    hR := hR
    lipschitz := fun s _=>(hL s).lipschitzOnWith
    cont := fun y _=> (hV.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    norm_le := fun s _ y _=>hC s y
    C_mul_le_R := le_rfl }
  exact hpl.exists_forall_hasDerivWithinAt_Icc_eq x

theorem compactHamiltonian_exists_Icc (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hk : HasCompactSupport H) (a b t : ℝ) (ht : t∈Icc a b) (x : P) :
    ∃ f : ℝ→P, f t=x ∧ ∀ s∈Icc a b, HasDerivWithinAt f
      (spatialHamiltonianField H (s,f s)) (Icc a b) s :=
  compactSmoothField_exists_Icc _ (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hk) a b t ht x

#print axioms compactSmoothField_uniform
#print axioms compactHamiltonian_exists_Icc
end ThomasYauPrimitive
