import K3FlowTaylorBound
import K3GenericVariationalODE
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
noncomputable section
set_option maxHeartbeats 1000000
namespace ThomasYauPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem genericField_derivative_lipschitz (V : ℝ × E→E)
    (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ V) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ V) := contDiffOn_univ.mp
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hV.contDiffOn).2
  exact compactSmooth_lipschitz_generic (fderiv ℝ V) hD (hk.fderiv ℝ)

theorem genericField_taylor_bound (V : ℝ × E→E)
    (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ L : ℝ≥0, ∀ p q, ‖V q-V p-fderiv ℝ V p (q-p)‖≤L*‖q-p‖^2 := by
  obtain ⟨L,hL⟩ := genericField_derivative_lipschitz V hV hk
  refine ⟨L,?_⟩
  intro p q
  let C := ‖q-p‖
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le' (f := V) (s := closedBall p C)
    (φ := fderiv ℝ V p) (C := (L:ℝ)*C)
    (fun x _=>hV.differentiable (by simp) x)
    (fun x hx=>by
      have he := hL.dist_le_mul x p
      rw [dist_eq_norm,dist_eq_norm] at he
      exact he.trans (mul_le_mul_of_nonneg_left (by simpa [Metric.mem_closedBall,dist_eq_norm] using hx) L.property))
    (convex_closedBall p C) (mem_closedBall_self (norm_nonneg _)) (show q∈closedBall p C from by simp [C,Metric.mem_closedBall,dist_eq_norm])
  exact h.trans_eq (by dsimp [C]; ring)

theorem genericField_spatial_taylor_bound (V : ℝ × E→E)
    (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ L : ℝ≥0, ∀ t (p q : E), ‖V (t,q)-V (t,p)-genericLinearization V (t,p) (q-p)‖≤L*‖q-p‖^2 := by
  obtain ⟨L,hL⟩ := genericField_taylor_bound V hV hk
  refine ⟨L,?_⟩
  intro t p q
  have he := hL (t,p) (t,q)
  simpa [genericLinearization,Prod.norm_def] using he

#print axioms genericField_spatial_taylor_bound
end ThomasYauPrimitive
