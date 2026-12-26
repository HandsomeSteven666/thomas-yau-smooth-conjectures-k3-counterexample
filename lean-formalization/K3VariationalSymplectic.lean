import K3LinearVariationalODE
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem variationalODE_symplectic (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hK : HasCompactSupport H) (t s : ℝ) (_hts : t≤s) (x : P)
    (U : ℝ→Op) (hU : U t=ContinuousLinearMap.id ℝ P)
    (hD : ∀ a∈Icc t s, HasDerivWithinAt U
      ((trajectoryLinearization (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
        (spatialHamiltonianField_compact H hK) t x a).comp (U a)) (Icc t s) a)
    (v w : P) (a : ℝ) (ha : a∈Icc t s) :
    (wedge (U a v) (U a w)).re=(wedge v w).re := by
  let V := spatialHamiltonianField H
  let A := trajectoryLinearization V (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hK) t x
  let f : ℝ→ℝ := fun a=>(wedge (U a v) (U a w)).re
  have hDv (a : ℝ) (ha : a∈Icc t s) : HasDerivWithinAt (fun r=>U r v) (A a (U a v)) (Icc t s) a := by
    have h := (hD a ha).clm_apply (hasDerivWithinAt_const a (Icc t s) v)
    simpa using h
  have hDw (a : ℝ) (ha : a∈Icc t s) : HasDerivWithinAt (fun r=>U r w) (A a (U a w)) (Icc t s) a := by
    have h := (hD a ha).clm_apply (hasDerivWithinAt_const a (Icc t s) w)
    simpa using h
  have hf (a : ℝ) (ha : a∈Icc t s) : HasDerivWithinAt f 0 (Icc t s) a := by
    have hv := hDv a ha
    have hw := hDw a ha
    have hv1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt a hv
    have hv2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt a hv
    have hw1 := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt a hw
    have hw2 := (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivWithinAt a hw
    have hd := (hv1.mul hw2).sub (hw1.mul hv2)
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt a hd
    have hzero := HamiltonianLinearization_symplectic H hH
      (a,globalFieldFlow V (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t x a) (U a v) (U a w)
    have hEq : ((A a (U a v)).1*(U a w).2+(U a v).1*(A a (U a w)).2-
      ((A a (U a w)).1*(U a v).2+(U a w).1*(A a (U a v)).2)).re=0 := by
      change (wedge (A a (U a v)) (U a w)).re+(wedge (U a v) (A a (U a w))).re=0 at hzero
      rw [←Complex.add_re] at hzero
      convert hzero using 1
      congr 1
      simp [wedge]
      ring
    convert h using 1
    exact hEq.symm
  have hinit : f t=(wedge v w).re := by simp [f,hU]
  have hright (a : ℝ) (ha : a∈Ico t s) : HasDerivWithinAt f 0 (Ici a) a :=
    (hf a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha)
  exact eq_of_has_deriv_right_eq hright (fun a _=>hasDerivWithinAt_const a (Ici a) (wedge v w).re)
    (fun a ha=>(hf a ha).continuousWithinAt) continuousOn_const hinit a ha

theorem actualVariational_symplectic_exists (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hK : HasCompactSupport H) (t s : ℝ) (hts : t≤s) (x : P) :
    ∃ U : ℝ→Op, U t=ContinuousLinearMap.id ℝ P ∧
      (∀ a∈Icc t s, HasDerivWithinAt U
        ((trajectoryLinearization (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
          (spatialHamiltonianField_compact H hK) t x a).comp (U a)) (Icc t s) a) ∧
      ∀ a∈Icc t s, ∀ v w : P, (wedge (U a v) (U a w)).re=(wedge v w).re := by
  obtain ⟨U,hU,hD⟩ := actualVariationalODE_exists _ (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hK) t s hts x
  exact ⟨U,hU,hD,fun a ha v w=>variationalODE_symplectic H hH hK t s hts x U hU hD v w a ha⟩

#print axioms actualVariational_symplectic_exists
end ThomasYauPrimitive
