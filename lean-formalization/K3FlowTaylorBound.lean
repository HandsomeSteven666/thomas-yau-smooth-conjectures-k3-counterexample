import K3HamiltonianLinearization
import K3CompactFieldODE
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
set_option maxHeartbeats 1000000
namespace ThomasYauPrimitive

theorem compactSmooth_lipschitz_generic {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E→F)
    (hf : ContDiff ℝ ∞ f) (hk : HasCompactSupport f) :
    ∃ L : ℝ≥0, LipschitzWith L f := by
  have hD : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨L,hL⟩ := compactSupport_norm_bound (fderiv ℝ f) hD (hk.fderiv ℝ)
  exact ⟨L,lipschitzWith_of_nnnorm_fderiv_le (hf.differentiable (by simp)) (fun p=>hL p)⟩

theorem compactField_derivative_lipschitz (V : ℝ × P→P)
    (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ L : ℝ≥0, LipschitzWith L (fderiv ℝ V) := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ V) := contDiffOn_univ.mp
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hV.contDiffOn).2
  exact compactSmooth_lipschitz_generic (fderiv ℝ V) hD (hk.fderiv ℝ)

theorem compactField_taylor_bound (V : ℝ × P→P)
    (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ L : ℝ≥0, ∀ p q, ‖V q-V p-fderiv ℝ V p (q-p)‖≤L*‖q-p‖^2 := by
  obtain ⟨L,hL⟩ := compactField_derivative_lipschitz V hV hk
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

theorem compactField_spatial_taylor_bound (V : ℝ × P→P)
    (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) :
    ∃ L : ℝ≥0, ∀ t (p q : P), ‖V (t,q)-V (t,p)-spatialLinearization V (t,p) (q-p)‖≤L*‖q-p‖^2 := by
  obtain ⟨L,hL⟩ := compactField_taylor_bound V hV hk
  refine ⟨L,?_⟩
  intro t p q
  have he := hL (t,p) (t,q)
  simpa [spatialLinearization,Prod.norm_def] using he

#print axioms compactField_spatial_taylor_bound
end ThomasYauPrimitive
