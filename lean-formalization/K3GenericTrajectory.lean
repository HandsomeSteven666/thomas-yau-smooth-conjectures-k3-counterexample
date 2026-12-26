import K3GenericGlobalFlow
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem genericTrajectory_contDiffNat (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) (n : ℕ) :
    ContDiff ℝ n (globalBanachFlow V hV hk t x) := by
  let F := globalBanachFlow V hV hk t x
  have hD (s : ℝ) : HasDerivAt F (V (s,F s)) s := globalBanachFlow_deriv V hV hk t x s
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

theorem genericTrajectory_smooth (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) :
    ContDiff ℝ ∞ (globalBanachFlow V hV hk t x) := by
  rw [contDiff_infty]
  exact genericTrajectory_contDiffNat V hV hk t x

#print axioms genericTrajectory_smooth
end ThomasYauPrimitive
