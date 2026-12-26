import K3ComplexDoubleSummable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric MeasureTheory
namespace ThomasYauDeform

theorem circle_integral_hasSum_uniform {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (g : ℕ → ℂ → F) (f : ℂ → F)
    (a : ℂ) (R : ℝ) (hR : 0<R) (B : ℕ → ℝ)
    (hc : ∀ n, ContinuousOn (g n) (sphere a R))
    (hB : Summable B) (hb : ∀ n z, z ∈ sphere a R → ‖g n z‖ ≤ B n)
    (hf : ∀ z ∈ sphere a R, HasSum (fun n => g n z) (f z)) :
    HasSum (fun n => circleIntegral (g n) a R) (circleIntegral f a R) := by
  simp only [circleIntegral_def_Icc]
  let μ := volume.restrict (Icc (0:ℝ) (2*Real.pi))
  haveI : IsFiniteMeasure μ := ⟨by rw [show μ Set.univ = volume (Icc (0:ℝ) (2*Real.pi)) by simp [μ]]; exact isCompact_Icc.measure_lt_top⟩
  let d := fun θ : ℝ => circleMap 0 R θ * Complex.I
  have hd : Continuous d := (continuous_circleMap 0 R).mul continuous_const
  have hn : ∀ θ, ‖d θ‖ = R := by
    intro θ
    simp [d,norm_mul,norm_circleMap_zero,abs_of_pos hR]
  simp only [deriv_circleMap]
  change HasSum (fun n => ∫ θ, d θ • g n (circleMap a R θ) ∂μ)
    (∫ θ, d θ • f (circleMap a R θ) ∂μ)
  apply MeasureTheory.hasSum_integral_of_dominated_convergence (fun n (_ : ℝ) => R * B n)
  · intro n
    have hC : ContinuousOn (fun θ => g n (circleMap a R θ)) (Icc (0:ℝ) (2*Real.pi)) :=
      (hc n).comp (continuous_circleMap a R).continuousOn
        (fun θ _ => circleMap_mem_sphere _ hR.le θ)
    exact (hd.continuousOn.smul hC).aestronglyMeasurable measurableSet_Icc
  · intro n
    exact Eventually.of_forall fun θ => by
      rw [norm_smul,hn]
      exact mul_le_mul_of_nonneg_left (hb n _ (circleMap_mem_sphere _ hR.le θ)) hR.le
  · exact Eventually.of_forall fun _ => hB.mul_left R
  · exact integrable_const _
  · exact Eventually.of_forall fun θ => (hf _ (circleMap_mem_sphere _ hR.le θ)).const_smul (d θ)

#print axioms circle_integral_hasSum_uniform
end ThomasYauDeform
