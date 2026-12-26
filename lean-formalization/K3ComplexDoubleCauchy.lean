import K3DeformComplexLineAnalytic
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric ThomasYauAtlas
namespace ThomasYauDeform

-- Osgood's first step is sufficient here: actual transition maps
-- already continuous, so the classical twofold Cauchy representation
-- follows directly from the pinned one-variable Cauchy theorem.
theorem first_slice_differentiable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H→F) (U : Set H) (h : DifferentiableOn ℂ f U) (b : ℂ) (s : Set ℂ)
    (hs : ∀ x∈s, (x,b)∈U) :
    DifferentiableOn ℂ (fun x=>f (x,b)) s := by
  have hL : Differentiable ℂ (fun x : ℂ=>(x,b)) :=
    differentiable_id.prodMk (differentiable_const b)
  exact h.comp hL.differentiableOn hs

theorem second_slice_differentiable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (f : H→F) (U : Set H) (h : DifferentiableOn ℂ f U) (a : ℂ) (s : Set ℂ)
    (hs : ∀ x∈s, (a,x)∈U) :
    DifferentiableOn ℂ (fun x=>f (a,x)) s := by
  have hL : Differentiable ℂ (fun x : ℂ=>(a,x)) :=
    (differentiable_const a).prodMk differentiable_id
  exact h.comp hL.differentiableOn hs

theorem complex_double_cauchy {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (f : H→F) (U : Set H) (hf : DifferentiableOn ℂ f U)
    (a b w v : ℂ) (R S : ℝ)
    (hK : closedBall a R ×ˢ closedBall b S⊆U)
    (hw : w∈ball a R) (hv : v∈ball b S) :
    f (w,v)=((2*Real.pi*Complex.I:ℂ)⁻¹) •
      circleIntegral (fun z=>(z-w)⁻¹ • (((2*Real.pi*Complex.I:ℂ)⁻¹) •
        circleIntegral (fun t=>(t-v)⁻¹ • f (z,t)) b S)) a R := by
  have h1 : DifferentiableOn ℂ (fun z=>f (z,v)) (closedBall a R) :=
    first_slice_differentiable f U hf v _ (fun z hz=>hK ⟨hz,ball_subset_closedBall hv⟩)
  have hpi : (2*Real.pi*Complex.I:ℂ)≠0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hOuter : f (w,v)=((2*Real.pi*Complex.I:ℂ)⁻¹) •
      circleIntegral (fun z=>(z-w)⁻¹ • f (z,v)) a R := by
    rw [h1.circleIntegral_sub_inv_smul hw,smul_smul,inv_mul_cancel₀ hpi,one_smul]
  rw [hOuter]
  congr 1
  apply circleIntegral.integral_congr (le_of_lt (pos_of_mem_ball hw))
  intro z hz
  have hzK : z∈closedBall a R := sphere_subset_closedBall hz
  have h2 : DifferentiableOn ℂ (fun t=>f (z,t)) (closedBall b S) :=
    second_slice_differentiable f U hf z _ (fun t ht=>hK ⟨hzK,ht⟩)
  change (z-w)⁻¹ • f (z,v) = (z-w)⁻¹ • (((2*Real.pi*Complex.I:ℂ)⁻¹) • circleIntegral (fun t=>(t-v)⁻¹ • f (z,t)) b S)
  rw [h2.circleIntegral_sub_inv_smul hv]
  have hh : ((2*Real.pi*Complex.I:ℂ)⁻¹) • ((2*Real.pi*Complex.I:ℂ) • f (z,v))=f (z,v) := by
    rw [smul_smul,inv_mul_cancel₀ hpi,one_smul]
  rw [hh]

#print axioms complex_double_cauchy
end ThomasYauDeform
