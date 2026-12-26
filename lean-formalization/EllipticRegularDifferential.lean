import EllipticInfinityDifferential
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner
theorem scaled_local_two_holomorphic_sheets (c s : ℝ) (x₀ : ℂ) (h₀ : scaledQ c s x₀ ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : ℂ → ℂ,
      DifferentiableOn ℂ f U ∧ ∀ x ∈ U,
        f x ≠ -f x ∧ (f x)^2 = scaledQ c s x ∧
        ∀ y, y^2=scaledQ c s x ↔ y=f x ∨ y= -f x := by
  let ratio : ℂ → ℂ := fun x => scaledQ c s x / scaledQ c s x₀
  let U : Set ℂ := {x | 0 < (ratio x).re}
  let f : ℂ → ℂ := fun x => root (scaledQ c s x₀)*root (ratio x)
  have hr : Continuous ratio := by unfold ratio scaledQ; fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hr)
  have hx0 : x₀ ∈ U := by change 0 < (scaledQ c s x₀ / scaledQ c s x₀).re; simp [h₀]
  refine ⟨U,hU,hx0,f,?_,?_⟩
  · intro x hx
    have hdiff : DifferentiableAt ℂ ratio x := by unfold ratio scaledQ; fun_prop
    unfold f root
    exact (differentiableAt_const _).mul (hdiff.cpow_const (Or.inl hx)) |>.differentiableWithinAt
  · intro x hx
    have hsq : (f x)^2 = scaledQ c s x := by
      unfold f ratio
      rw [mul_pow,root_sq,root_sq,mul_div_cancel₀ _ h₀]
    have hq : scaledQ c s x ≠ 0 := by
      intro hz
      change 0 < (scaledQ c s x/scaledQ c s x₀).re at hx
      rw [hz,zero_div] at hx
      simpa using hx
    have hne : f x ≠ 0 := by intro hz; rw [hz] at hsq; simp at hsq; exact hq hsq.symm
    refine ⟨?_,hsq,?_⟩
    · intro h
      have hh : (2:ℂ)*f x=0 := by linear_combination h
      exact hne ((mul_eq_zero.mp hh).resolve_left (by norm_num))
    · intro y
      rw [← hsq,square_fiber_exact]


theorem regular_differential (c s : ℝ) (x₀ : ℂ) (hx : scaledQ c s x₀≠0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀∈U ∧ ∃ f : ℂ→ℂ, DifferentiableOn ℂ f U ∧
    (∀ x∈U, f x≠0 ∧ (f x)^2=scaledQ c s x ∧
      DifferentiableAt ℂ (fun z => 1/f z) x ∧ 1/f x≠0) ∧
      Nonempty (scaledSheetSet c s U f ≃ₜ U) ∧ Nonempty (scaledSheetSet c s U (fun x => -f x) ≃ₜ U) := by
  obtain ⟨U,hU,hxU,f,hf,hfs⟩ := scaled_local_two_holomorphic_sheets c s x₀ hx
  have hsq x hx := (hfs x hx).2.1
  have hnsq (x : ℂ) (hx : x∈U) : (-f x)^2=scaledQ c s x := by simpa using hsq x hx
  refine ⟨U,hU,hxU,f,hf,?_,⟨scaledSheetHomeo c s U f hf.continuousOn hsq⟩,
    ⟨scaledSheetHomeo c s U (fun z => -f z) hf.neg.continuousOn hnsq⟩⟩
  intro x hx
  have hne : f x≠0 := fun h => (hfs x hx).1 (by rw [h,neg_zero])
  exact ⟨hne,hsq x hx,(differentiableAt_const _).div ((hf x hx).differentiableAt (hU.mem_nhds hx)) hne,div_ne_zero one_ne_zero hne⟩

-- Exact compatibility whenever actual coordinate curves are related by a differentiable transition.
theorem differential_chain_compatibility (x y T : ℂ→ℂ) (z dX dT : ℂ)
    (hx : HasDerivAt x dX (T z)) (hT : HasDerivAt T dT z) :
    deriv (x ∘ T) z / y (T z) = (dX/y (T z))*dT := by
  rw [(hx.comp z hT).deriv]
  ring

#print axioms regular_differential
#print axioms differential_chain_compatibility
end ThomasYauInner
