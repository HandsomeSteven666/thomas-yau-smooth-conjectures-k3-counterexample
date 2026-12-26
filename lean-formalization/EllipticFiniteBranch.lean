import EllipticInfinityChart
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem scaled_branch_square_model (c s : ℝ) (hs : s≠0) (a : ℂ) (ha : a∈branchValues c s) :
    ∃ U : Set ℂ, IsOpen U ∧ a∈U ∧ ∃ g : ℂ→ℂ,
      ContinuousOn g U ∧ ∀ x∈U, g x≠0 ∧ ∀ y : ℂ,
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
    have hslit : ratio x∈Complex.slitPlane := Or.inl hx
    have hcont : ContinuousAt root (ratio x) := continuousAt_cpow_const hslit
    exact (continuousAt_const.mul (hcont.comp hr.continuousAt)).continuousWithinAt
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

abbrev ScaledOver (c s : ℝ) (U : Set ℂ) := {p : Scaled c s // p.val.1∈U}
abbrev ScaledSquare (a : ℂ) (U : Set ℂ) := {w : ℂ // w^2+a∈U}

def scaledBranchCoordinate (c s : ℝ) (a : ℂ) (U : Set ℂ) (g : ℂ→ℂ) (hg : ContinuousOn g U)
    (he : ∀ x∈U, g x≠0 ∧ ∀ y : ℂ, y^2=scaledQ c s x ↔ (y/g x)^2=x-a) :
    ScaledOver c s U ≃ₜ ScaledSquare a U where
  toFun p := ⟨p.val.val.2/g p.val.val.1,by
    have h := ((he _ p.property).2 _).mp p.val.property
    rw [h,sub_add_cancel]; exact p.property⟩
  invFun w := ⟨⟨(w.val^2+a,w.val*g (w.val^2+a)),by
    have hh := he (w.val^2+a) w.property
    apply (hh.2 _).mpr
    rw [mul_div_cancel_right₀ _ hh.1,add_sub_cancel_right]⟩,w.property⟩
  left_inv := by
    intro p
    have hh := he p.val.val.1 p.property
    have h := (hh.2 _).mp p.val.property
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · change (p.val.val.2/g p.val.val.1)^2+a=p.val.val.1
      rw [h,sub_add_cancel]
    · change (p.val.val.2/g p.val.val.1)*g ((p.val.val.2/g p.val.val.1)^2+a)=p.val.val.2
      rw [h,sub_add_cancel,div_mul_cancel₀ _ hh.1]
  right_inv := fun w => Subtype.ext (mul_div_cancel_right₀ _ (he _ w.property).1)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hy : Continuous (fun p : ScaledOver c s U => p.val.val.2) := by fun_prop
    have hx : Continuous (fun p : ScaledOver c s U => (⟨p.val.val.1,p.property⟩ : U)) := by
      apply Continuous.subtype_mk; fun_prop
    exact hy.div ((continuousOn_iff_continuous_restrict.mp hg).comp hx) (fun p => (he _ p.property).1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hx : Continuous (fun w : ScaledSquare a U => w.val^2+a) := by fun_prop
    have hU : Continuous (fun w : ScaledSquare a U => (⟨w.val^2+a,w.property⟩ : U)) := hx.subtype_mk _
    exact hx.prodMk (continuous_subtype_val.mul ((continuousOn_iff_continuous_restrict.mp hg).comp hU))

theorem scaled_all_finite_branch_charts (c s : ℝ) (hs : s≠0) (a : ℂ) (ha : a∈branchValues c s) :
    ∃ U : Set ℂ, IsOpen U ∧ a∈U ∧ ∃ e : ScaledOver c s U ≃ₜ ScaledSquare a U,
      ∀ p, (e p).val^2=p.val.val.1-a := by
  obtain ⟨U,hU,haU,g,hg,he⟩ := scaled_branch_square_model c s hs a ha
  exact ⟨U,hU,haU,scaledBranchCoordinate c s a U g hg he,fun p => ((he _ p.property).2 _).mp p.val.property⟩

#print axioms scaled_all_finite_branch_charts
end ThomasYauInner
