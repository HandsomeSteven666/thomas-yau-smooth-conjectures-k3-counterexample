import K3GlobalFieldFlow
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem globalTrajectory_contDiffNat (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) (n : ℕ) :
    ContDiff ℝ n (globalFieldFlow V hV hk t x) := by
  let F := globalFieldFlow V hV hk t x
  have hD (s : ℝ) : HasDerivAt F (V (s,F s)) s := globalFieldFlow_deriv V hV hk t x s
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    exact continuous_iff_continuousAt.mpr (fun s=>(hD s).continuousAt)
  | succ n ih =>
    have he : deriv F = fun s=>V (s,F s) := funext (fun s=>(hD s).deriv)
    have h : ContDiff ℝ n (fun s=>V (s,F s)) :=
      (hV.of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.prodMk ih)
    rw [Nat.cast_succ,contDiff_succ_iff_deriv]
    refine ⟨fun s=>(hD s).differentiableAt,?_ ,?_⟩
    · intro hh; simp at hh
    · rw [he]; exact h

theorem globalTrajectory_smooth (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) :
    ContDiff ℝ ∞ (globalFieldFlow V hV hk t x) := by
  rw [contDiff_infty]
  exact globalTrajectory_contDiffNat V hV hk t x

#print axioms globalTrajectory_smooth
end ThomasYauPrimitive
