import K3VariationalSymplectic
import K3FlowInitialDerivative
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem actualHamiltonianFlow_initial_derivative_symplectic_forward
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (t s : ℝ) (hts : t≤s) (x : P) :
    let F := fun y=>globalFieldFlow (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t y s
    DifferentiableAt ℝ F x ∧
      ∀ v w : P, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re := by
  obtain ⟨U,hU,hD,hω⟩ := actualVariational_symplectic_exists H hH hK t s hts x
  have h := variational_is_initial_derivative (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hK) t s hts x U hU hD
  exact ⟨h.differentiableAt,fun v w=>by rw [h.fderiv]; exact hω s ⟨hts,le_rfl⟩ v w⟩

#print axioms actualHamiltonianFlow_initial_derivative_symplectic_forward
end ThomasYauPrimitive
