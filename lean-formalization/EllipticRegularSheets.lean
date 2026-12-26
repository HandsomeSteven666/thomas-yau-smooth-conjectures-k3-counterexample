import EllipticInfinityOpenHomeo
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner
theorem scaled_local_two_continuous_sheets (c s : ℝ) (x₀ : ℂ) (h₀ : scaledQ c s x₀ ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : ℂ → ℂ,
      ContinuousOn f U ∧ ∀ x ∈ U,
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
    have hslit : ratio x ∈ Complex.slitPlane := Or.inl hx
    have hcont : ContinuousAt root (ratio x) := continuousAt_cpow_const hslit
    exact (continuousAt_const.mul (hcont.comp hr.continuousAt)).continuousWithinAt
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

def scaledSheetSet (c s : ℝ) (U : Set ℂ) (f : ℂ → ℂ) : Set (ScaledOver c s U) :=
  {p | p.val.val.2 = f p.val.val.1}

def scaledProjection (c s : ℝ) (U : Set ℂ) (p : ScaledOver c s U) : U := ⟨p.val.val.1,p.property⟩

theorem scaled_continuous_projection (c s : ℝ) (U : Set ℂ) : Continuous (scaledProjection c s U) := by
  apply Continuous.subtype_mk
  fun_prop

def scaledSheetHomeo (c s : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (hsq : ∀ x ∈ U, (f x)^2=scaledQ c s x) : scaledSheetSet c s U f ≃ₜ U where
  toFun := fun z => scaledProjection c s U z.val
  invFun := fun x => ⟨⟨⟨(x.val,f x.val),hsq x.val x.property⟩,x.property⟩,rfl⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact z.property.symm
  right_inv := by intro x; apply Subtype.ext; rfl
  continuous_toFun := (scaled_continuous_projection c s U).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prod_mk (continuousOn_iff_continuous_restrict.mp hf)

theorem scaled_sheet_closed (c s : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f U) :
    IsClosed (scaledSheetSet c s U f) := by
  have h₁ : Continuous (fun p : ScaledOver c s U => p.val.val.2) := by fun_prop
  have h₂ : Continuous (fun p : ScaledOver c s U => f p.val.val.1) :=
    (continuousOn_iff_continuous_restrict.mp hf).comp (scaled_continuous_projection c s U)
  exact isClosed_eq h₁ h₂

theorem scaled_actual_local_sheet_homeos (c s : ℝ) (x₀ : ℂ) (h₀ : scaledQ c s x₀ ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : ℂ → ℂ,
      IsOpen (scaledSheetSet c s U f) ∧ IsOpen (scaledSheetSet c s U (fun x => -f x)) ∧
      Disjoint (scaledSheetSet c s U f) (scaledSheetSet c s U (fun x => -f x)) ∧
      scaledSheetSet c s U f ∪ scaledSheetSet c s U (fun x => -f x) = univ ∧
      Nonempty (scaledSheetSet c s U f ≃ₜ U) ∧ Nonempty (scaledSheetSet c s U (fun x => -f x) ≃ₜ U) := by
  obtain ⟨U,hU,hx,f,hf,hfiber⟩ := scaled_local_two_continuous_sheets c s x₀ h₀
  have hnf : ContinuousOn (fun x => -f x) U := hf.neg
  have hsq : ∀ x ∈ U, (f x)^2=scaledQ c s x := fun x hx => (hfiber x hx).2.1
  have hnsq : ∀ x ∈ U, (-f x)^2=scaledQ c s x := by
    intro x hx
    simpa using hsq x hx
  have hcomp : (scaledSheetSet c s U f)ᶜ = scaledSheetSet c s U (fun x => -f x) := by
    ext p
    change (¬ p.val.val.2 = f p.val.val.1) ↔ p.val.val.2 = -f p.val.val.1
    have hfib := hfiber p.val.val.1 p.property
    have hp := (hfib.2.2 p.val.val.2).mp p.val.property
    constructor
    · intro h; exact hp.resolve_left h
    · intro h he; exact hfib.1 (he.symm.trans h)
  have openP : IsOpen (scaledSheetSet c s U f) := by
    have h := (scaled_sheet_closed c s U (fun x => -f x) hnf).isOpen_compl
    rw [← hcomp,compl_compl] at h
    exact h
  have openN : IsOpen (scaledSheetSet c s U (fun x => -f x)) := by rw [← hcomp]; exact (scaled_sheet_closed c s U f hf).isOpen_compl
  refine ⟨U,hU,hx,f,openP,openN,?_,?_,⟨scaledSheetHomeo c s U f hf hsq⟩,⟨scaledSheetHomeo c s U (fun x => -f x) hnf hnsq⟩⟩
  · rw [←hcomp]; exact disjoint_compl_right
  · rw [←hcomp]; exact union_compl_self _


#print axioms scaled_actual_local_sheet_homeos
end ThomasYauInner
