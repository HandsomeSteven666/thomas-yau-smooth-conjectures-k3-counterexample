import K3DeformCriticalChart
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

-- A real-linear map preserving a nonzero complex symplectic form is
-- automatically complex-linear. This is the overlap test for local
-- complex-Darboux coordinates, not existence of those coordinates.
theorem real_linear_complex_of_wedge (D : H→L[ℝ]H) (c : ℂ) (hc : c≠0)
    (h : ∀ u v, wedge (D u) (D v)=c*wedge u v) :
    ∃ A : H→L[ℂ]H, A.restrictScalars ℝ=D := by
  have hi : Injective D := by
    intro u v he
    have hz : D (u-v)=0 := by rw [map_sub,he,sub_self]
    have hx := h (u-v) (0,1)
    have hy := h (u-v) (1,0)
    rw [hz] at hx hy
    simp [wedge,hc] at hx hy
    apply sub_eq_zero.mp
    exact Prod.ext hx (sub_eq_zero.mpr (sub_eq_zero.mp hy).symm)
  have hs : Surjective D := LinearMap.surjective_of_injective hi
  have hI (u : H) : D (Complex.I • u)=Complex.I • D u := by
    have hW (v : H) : wedge (D (Complex.I • u)) v=wedge (Complex.I • D u) v := by
      obtain ⟨w,rfl⟩ := hs v
      rw [h]
      have h1 : wedge (Complex.I • u) w=Complex.I*wedge u w := by simp [wedge]; ring
      have h2 : wedge (Complex.I • D u) (D w)=Complex.I*wedge (D u) (D w) := by simp [wedge]; ring
      rw [h1,h2,h]; ring
    have hx := hW (0,1)
    have hy := hW (1,0)
    simp [wedge] at hx hy
    exact Prod.ext hx hy
  have hsmul (a : ℂ) (u : H) : D (a • u)=a • D u := by
    have he : a = (a.re:ℂ)+(a.im:ℂ)*Complex.I := by
      exact (Complex.re_add_im a).symm
    conv_lhs => rw [he,add_smul,mul_smul]
    conv_rhs => rw [he,add_smul,mul_smul]
    change D (a.re • u+a.im • (Complex.I • u))=a.re • D u+a.im • (Complex.I • D u)
    rw [map_add,map_smul,map_smul,hI]
  let A : H→L[ℂ]H :=
    { toLinearMap := {
        toFun := D
        map_add' := D.map_add
        map_smul' := hsmul }
      cont := D.continuous }
  refine ⟨A,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem differentiable_complex_of_wedge (f : H→H) (x : H) (hD : DifferentiableAt ℝ f x)
    (c : ℂ) (hc : c≠0)
    (h : ∀ u v, wedge (fderiv ℝ f x u) (fderiv ℝ f x v)=c*wedge u v) :
    DifferentiableAt ℂ f x := by
  obtain ⟨A,hA⟩ := real_linear_complex_of_wedge _ c hc h
  exact ((differentiableAt_iff_restrictScalars ℝ hD).2 ⟨A,hA⟩)

theorem overlap_holomorphic_of_local_normal_forms (f : H→H) (U : Set H)
    (hU : IsOpen U) (hD : ContDiffOn ℝ ∞ f U)
    (h : ∀ x∈U, ∃ c : ℂ, c≠0 ∧
      ∀ u v, wedge (fderiv ℝ f x u) (fderiv ℝ f x v)=c*wedge u v) :
    DifferentiableOn ℂ f U := by
  intro x hx
  obtain ⟨c,hc,hw⟩ := h x hx
  exact (differentiable_complex_of_wedge f x
    ((hD.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)) c hc hw).differentiableWithinAt

#print axioms real_linear_complex_of_wedge
#print axioms overlap_holomorphic_of_local_normal_forms
end ThomasYauDeform
