import K3ActualFlowSymplectic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem symplecticLinear_injective (D : Op)
    (hω : ∀ v w : P, (wedge (D v) (D w)).re=(wedge v w).re) :
    Function.Injective D := by
  intro v w h
  let u := v-w
  have hu : D u=0 := by simp [u,h]
  have hw (z : P) : (wedge u z).re=0 := by rw [←hω u z,hu]; simp [wedge]
  have hA := wedge_real_all_complex_directions u ((0,1):P) (fun a=>hw (a • ((0,1):P)))
  have hB := wedge_real_all_complex_directions u ((1,0):P) (fun a=>hw (a • ((1,0):P)))
  have h1 : u.1=0 := by simpa [wedge] using hA
  have h2 : u.2=0 := by simpa [wedge] using hB
  exact sub_eq_zero.mp (show u=0 from Prod.ext h1 h2)

def symplecticLinear_equiv (D : Op)
    (hω : ∀ v w : P, (wedge (D v) (D w)).re=(wedge v w).re) : P ≃L[ℝ]P :=
  ContinuousLinearEquiv.ofBijective D (LinearMap.ker_eq_bot.mpr (symplecticLinear_injective D hω))
    (LinearMap.range_eq_top.mpr (LinearMap.injective_iff_surjective.mp (symplecticLinear_injective D hω)))

theorem symplecticLinear_equiv_apply (D : Op)
    (hω : ∀ v w : P, (wedge (D v) (D w)).re=(wedge v w).re) (v : P) :
    symplecticLinear_equiv D hω v=D v := rfl

theorem actualHamiltonianFlow_initial_derivative_symplectic
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (t s : ℝ) (x : P) :
    let F := fun y=>globalFieldFlow (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t y s
    DifferentiableAt ℝ F x ∧
      ∀ v w : P, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re := by
  by_cases hts : t≤s
  · exact actualHamiltonianFlow_initial_derivative_symplectic_forward H hH hK t s hts x
  · have hst := le_of_not_ge hts
    let V := spatialHamiltonianField H
    let hV := spatialHamiltonianField_smooth H hH
    let hkV := spatialHamiltonianField_compact H hK
    let F : P→P := fun y=>globalFieldFlow V hV hkV t y s
    let G : P→P := fun y=>globalFieldFlow V hV hkV s y t
    have hforward := actualHamiltonianFlow_initial_derivative_symplectic_forward H hH hK s t hst (F x)
    change DifferentiableAt ℝ G (F x) ∧
      ∀ v w : P, (wedge (fderiv ℝ G (F x) v) (fderiv ℝ G (F x) w)).re=(wedge v w).re at hforward
    let D := fderiv ℝ G (F x)
    let E := symplecticLinear_equiv D hforward.2
    have hD : HasFDerivAt G (E:P→L[ℝ]P) (F x) := hforward.1.hasFDerivAt
    have hF : Continuous F := (globalFieldFlowHomeo V hV hkV t s).continuous
    have he : ∀ᶠ y in 𝓝 x, G (F y)=y := Filter.Eventually.of_forall (fun y=>
      (globalFieldFlow_comp V hV hkV t s t y).trans (globalFieldFlow_initial V hV hkV t y))
    have hf := hD.of_local_left_inverse hF.continuousAt he
    change DifferentiableAt ℝ F x ∧ ∀ v w : P, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re
    refine ⟨hf.differentiableAt,?_⟩
    intro v w
    rw [hf.fderiv]
    have hω := hforward.2 (E.symm v) (E.symm w)
    change (wedge (E (E.symm v)) (E (E.symm w))).re=(wedge (E.symm v) (E.symm w)).re at hω
    rw [E.apply_symm_apply,E.apply_symm_apply] at hω
    exact hω.symm

#print axioms actualHamiltonianFlow_initial_derivative_symplectic
end ThomasYauPrimitive
