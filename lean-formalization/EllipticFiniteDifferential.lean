import EllipticSecondCountable
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner
theorem scaled_holomorphic_branch_square_model (c s : ℝ) (hs : s≠0) (a : ℂ) (ha : a∈branchValues c s) :
    ∃ U : Set ℂ, IsOpen U ∧ a∈U ∧ ∃ g : ℂ→ℂ,
      DifferentiableOn ℂ g U ∧ ∀ x∈U, g x≠0 ∧ ∀ y : ℂ,
        y^2=scaledQ c s x ↔ (y/g x)^2=x-a := by
  let A := -(c:ℂ)*(s:ℂ)^2
  let B := Complex.I*(s:ℂ)^2
  let C := -Complex.I*(s:ℂ)^2
  obtain ⟨hAB,hAC,hBC⟩ := branchValues_distinct c s hs
  have hfact (x : ℂ) : scaledQ c s x=(x-A)*(x-B)*(x-C) := by
    unfold scaledQ A B C
    ring_nf
    simp [Complex.I_sq]
    ring
  have hfac : ∃ b d : ℂ, a≠b ∧ a≠d ∧ ∀ x, scaledQ c s x=(x-a)*((x-b)*(x-d)) := by
    rcases (show a=A ∨ a=B ∨ a=C by simpa [branchValues,A,B,C] using ha) with h|h|h
    · subst a; exact ⟨B,C,hAB,hAC,fun x => by rw [hfact]; ring⟩
    · subst a; exact ⟨A,C,hAB.symm,hBC,fun x => by rw [hfact]; ring⟩
    · subst a; exact ⟨A,B,hAC.symm,hBC.symm,fun x => by rw [hfact]; ring⟩
  obtain ⟨b,d,hab,had,hfac⟩ := hfac
  let F : ℂ→ℂ := fun x => (x-b)*(x-d)
  have hFa : F a≠0 := mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr had)
  let ratio : ℂ→ℂ := fun x => F x/F a
  let U : Set ℂ := {x | 0<(ratio x).re}
  let g : ℂ→ℂ := fun x => root (F a)*root (ratio x)
  have hr : Continuous ratio := by unfold ratio F; fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hr)
  have hmem : a∈U := by change 0<(F a/F a).re; simp [hFa]
  refine ⟨U,hU,hmem,g,?_ ,?_⟩
  · intro x hx
    have hdiff : DifferentiableAt ℂ ratio x := by unfold ratio F; fun_prop
    unfold g root
    exact (differentiableAt_const _).mul (hdiff.cpow_const (Or.inl hx)) |>.differentiableWithinAt
  · intro x hx
    have hh : (g x)^2=F x := by unfold g ratio; rw [mul_pow,root_sq,root_sq,mul_div_cancel₀ _ hFa]
    have hF : F x≠0 := by
      intro h
      change 0<(F x/F a).re at hx
      rw [h,zero_div] at hx
      simpa using hx
    have hg : g x≠0 := by intro h; rw [h] at hh; simp at hh; exact hF hh.symm
    refine ⟨hg,fun y => ?_⟩
    rw [div_pow,hh,hfac,div_eq_iff hF]


theorem finite_branch_differential (c s : ℝ) (hs : s≠0) (a : ℂ) (ha : a∈branchValues c s) :
    ∃ U : Set ℂ, IsOpen U ∧ a∈U ∧ ∃ g : ℂ→ℂ,
      DifferentiableOn ℂ g U ∧ ∃ e : ScaledOver c s U ≃ₜ ScaledSquare a U,
      (∀ w : ScaledSquare a U,
        (e.symm w).val.val=(w.val^2+a,w.val*g (w.val^2+a))) ∧
      (∀ w : ℂ, w^2+a∈U →
        (2/g (w^2+a)≠0) ∧ DifferentiableAt ℂ (fun z : ℂ => 2/g (z^2+a)) w ∧
        (w≠0 → (deriv (fun z : ℂ => z^2+a) w)/(w*g (w^2+a))=2/g (w^2+a))) := by
  obtain ⟨U,hU,haU,g,hg,he⟩ := scaled_holomorphic_branch_square_model c s hs a ha
  refine ⟨U,hU,haU,g,hg,scaledBranchCoordinate c s a U g hg.continuousOn he,fun _ => rfl,?_⟩
  intro w hw
  have hgn := (he _ hw).1
  have hgd := ((hg _ hw).differentiableAt (hU.mem_nhds hw)).comp w ((differentiableAt_id.pow 2).add_const a)
  refine ⟨div_ne_zero (by norm_num) hgn,(differentiableAt_const (2:ℂ)).div hgd hgn,?_⟩
  intro hw0
  have hder : HasDerivAt (fun z : ℂ => z^2+a) (2*w) w := by
    convert ((hasDerivAt_id w).pow 2).add_const a using 1 <;> simp [id] <;> ring
  rw [hder.deriv]
  field_simp [hgn,hw0] <;> ring

#print axioms finite_branch_differential
end ThomasYauInner
