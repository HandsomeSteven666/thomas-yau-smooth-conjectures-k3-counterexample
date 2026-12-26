import K3ComplexDoubleSummable
import Mathlib.MeasureTheory.Integral.Bochner.Set
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas
namespace ThomasYauDeform

theorem inner_coefficient_continuous {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (f : H → F) (a b : ℂ) (R S : ℝ) (hS : 0<S) (n : ℕ)
    (hf : ContinuousOn f (sphere a R ×ˢ sphere b S)) :
    ContinuousOn (fun z => cauchyCoefficient1 (fun t => f (z,t)) b S n) (sphere a R) := by
  rw [continuousOn_iff_continuous_restrict]
  let d := fun θ : ℝ => circleMap 0 S θ * Complex.I
  let g : sphere a R → ℝ → F := fun z θ =>
    d θ • ((circleMap b S θ-b)^(n+1))⁻¹ • f (z,circleMap b S θ)
  have hl : Continuous (fun x : sphere a R × ℝ => ((x.1:ℂ),circleMap b S x.2)) :=
    continuous_subtype_val.comp continuous_fst |>.prodMk ((continuous_circleMap b S).comp continuous_snd)
  have hC : Continuous (fun x : sphere a R × ℝ => f ((x.1:ℂ),circleMap b S x.2)) :=
    hf.comp_continuous hl (fun x => ⟨x.1.property,circleMap_mem_sphere _ hS.le _⟩)
  have hN (x : sphere a R × ℝ) : circleMap b S x.2-b ≠ 0 := by
    have h := circleMap_mem_sphere b hS.le x.2
    apply norm_ne_zero_iff.mp
    rw [← dist_eq_norm,show dist (circleMap b S x.2) b = S from h]
    exact hS.ne'
  have hG : Continuous g.uncurry := by
    change Continuous (fun x : sphere a R × ℝ =>
      d x.2 • ((circleMap b S x.2-b)^(n+1))⁻¹ • f ((x.1:ℂ),circleMap b S x.2))
    have hD : Continuous (fun x : sphere a R × ℝ => d x.2) :=
      ((continuous_circleMap 0 S).mul continuous_const).comp continuous_snd
    have hP : Continuous (fun x : sphere a R × ℝ => ((circleMap b S x.2-b)^(n+1))⁻¹) :=
      (((continuous_circleMap b S).comp continuous_snd).sub continuous_const |>.pow _).inv₀
        (fun x => pow_ne_zero _ (hN x))
    exact hD.smul (hP.smul hC)
  have hI := continuous_parametric_integral_of_continuous (μ:=volume) hG
      (s:=Icc (0:ℝ) (2*Real.pi)) isCompact_Icc
  simpa [cauchyCoefficient1,circleIntegral_def_Icc,deriv_circleMap,d,g] using
    hI.const_smul ((2*Real.pi*Complex.I:ℂ)⁻¹)

#print axioms inner_coefficient_continuous
end ThomasYauDeform
