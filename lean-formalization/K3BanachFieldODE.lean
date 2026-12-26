import K3CompactFieldODE
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
noncomputable section
namespace ThomasYauPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
omit [CompleteSpace E] in
theorem compactBanachField_uniform (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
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
  have hinc : LipschitzWith 1 (fun x : E=>(t,x)) := LipschitzWith.prodMk_left t
  simpa using hLip.comp hinc

theorem compactBanachField_exists_Icc (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (a b t : ℝ) (ht : t∈Icc a b) (x : E) :
    ∃ f : ℝ→E, f t=x ∧ ∀ s∈Icc a b, HasDerivWithinAt f (V (s,f s)) (Icc a b) s := by
  obtain ⟨C,L,hC,hL⟩ := compactBanachField_uniform V hV hk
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

#print axioms compactBanachField_exists_Icc
end ThomasYauPrimitive
