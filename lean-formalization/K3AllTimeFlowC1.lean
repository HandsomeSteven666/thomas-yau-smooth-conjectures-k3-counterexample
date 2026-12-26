import K3FlowC1
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem actualHamiltonianFlow_contDiffOne (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hK : HasCompactSupport H) (t s : ℝ) :
    ContDiff ℝ 1 (fun x=>globalFieldFlow (spatialHamiltonianField H)
      (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t x s) := by
  let V := spatialHamiltonianField H
  let hV := spatialHamiltonianField_smooth H hH
  let hkV := spatialHamiltonianField_compact H hK
  by_cases ht : t≤s
  · exact actualFlow_contDiffOne_forward V hV hkV t s ht
  · have hs := le_of_not_ge ht
    let F := globalFieldFlowHomeo V hV hkV s t
    have hF : ContDiff ℝ 1 (F : P→P) := actualFlow_contDiffOne_forward V hV hkV s t hs
    have h (x : P) := actualHamiltonianFlow_initial_derivative_symplectic_forward H hH hK s t hs x
    change ContDiff ℝ 1 (F.symm:P→P)
    exact Homeomorph.contDiff_symm F
      (f₀' := fun x=>symplecticLinear_equiv (fderiv ℝ F x) (h x).2)
      (fun x=>(h x).1.hasFDerivAt) hF

theorem actualHamiltonianFlow_C1_symplectic (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hK : HasCompactSupport H) (t s : ℝ) :
    let F := globalFieldFlowHomeo (spatialHamiltonianField H)
      (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t s
    ContDiff ℝ 1 (F:P→P) ∧ ContDiff ℝ 1 (F.symm:P→P) ∧
      ∀ x v w, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re :=
  ⟨actualHamiltonianFlow_contDiffOne H hH hK t s,actualHamiltonianFlow_contDiffOne H hH hK s t,
    fun x=>(actualHamiltonianFlow_initial_derivative_symplectic H hH hK t s x).2⟩

#print axioms actualHamiltonianFlow_C1_symplectic
end ThomasYauPrimitive
