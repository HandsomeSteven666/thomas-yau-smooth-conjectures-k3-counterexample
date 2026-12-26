import K3DeformAlmostComplexSmooth
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

def dsigma (k : ℂ) (p : Packet) (z a u v : H) : ℂ :=
  fderiv ℝ (fun x=>deformedOmega k p x u v) z a

theorem deformed_complex_smooth (k : ℂ) (p : Packet) (u v : H) :
    ContDiffOn ℝ ∞ (fun z=>deformedOmega k p z u v) p.B := by
  have h₁ : ContDiffOn ℝ ∞ (fun z=>packetOmega k p z u v) p.B :=
    (packetOmega_smooth k p u v).restrict_scalars (𝕜:=ℝ)
  have h₂ : ContDiffOn ℝ ∞ (fun z=>Real.sqrt 3*packetBeta p z u v) p.B :=
    contDiff_const.contDiffOn.mul (packetBeta_smooth p u v)
  exact h₁.add (Complex.ofRealCLM.contDiff.comp_contDiffOn h₂)

theorem dsigma_formula (k : ℂ) (p : Packet) (z a u v : H) (hz : z∈p.B) :
    dsigma k p z a u v=fderiv ℂ (coefficient k p) z a*wedge u v+
      ((Real.sqrt 3*fderiv ℝ (fun x=>packetBeta p x u v) z a:ℝ):ℂ) := by
  have h₁ := ((coefficient_holomorphic k p).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have h₂ := ((packetBeta_smooth p u v).contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have hprod := (h₁.hasFDerivAt.mul_const (wedge u v)).restrictScalars ℝ
  have hbase := Complex.ofRealCLM.hasFDerivAt.comp z (h₂.hasFDerivAt.const_mul (Real.sqrt 3))
  have h := hprod.add hbase
  have he : (fun x=>deformedOmega k p x u v) = (fun x=>coefficient k p x*wedge u v+((Real.sqrt 3*packetBeta p x u v:ℝ):ℂ)) := by
    funext x
    unfold deformedOmega
    rw [packetOmega_coefficient]
  unfold dsigma
  rw [he]
  change fderiv ℝ (fun x=>coefficient k p x*wedge u v+(Complex.ofRealCLM∘fun x=>Real.sqrt 3*packetBeta p x u v) x) z a=_
  rw [h.fderiv]
  simp [mul_comm]

theorem dsigma_closed (k : ℂ) (p : Packet) (z u v w : H) (hz : z∈p.B) :
    dsigma k p z u v w+dsigma k p z v w u+dsigma k p z w u v=0 := by
  rw [dsigma_formula k p z u v w hz,dsigma_formula k p z v w u hz,dsigma_formula k p z w u v hz]
  have h₁ := cyclic_linear_wedge_zero (fderiv ℂ (coefficient k p) z) u v w
  have h₂ := congrArg Complex.ofReal (packetBeta_closed p z u v w hz)
  push_cast at h₂ ⊢
  linear_combination h₁+(Real.sqrt 3:ℂ)*h₂

theorem sigma_swap (k : ℂ) (p : Packet) (z u v : H) :
    deformedOmega k p z v u= -deformedOmega k p z u v := by
  unfold deformedOmega
  rw [packetOmega_coefficient,packetOmega_coefficient,packetBeta_formula,packetBeta_formula]
  simp [wedge,area]
  ring
theorem dsigma_swap (k : ℂ) (p : Packet) (z a u v : H) :
    dsigma k p z a v u= -dsigma k p z a u v := by
  unfold dsigma
  have he : (fun x=>deformedOmega k p x v u)=(fun x=> -deformedOmega k p x u v) :=
    funext (fun x=>sigma_swap k p x u v)
  rw [he,fderiv_neg]
  rfl

theorem sigma_add_left (k : ℂ) (p : Packet) (z u v w : H) :
    deformedOmega k p z (u+v) w=deformedOmega k p z u w+deformedOmega k p z v w := by
  unfold deformedOmega
  simp only [packetOmega_coefficient,packetBeta_formula,map_add]
  simp [wedge,area,Complex.add_re,Complex.add_im]
  ring
theorem sigma_real_smul_left (k : ℂ) (p : Packet) (z : H) (r : ℝ) (u w : H) :
    deformedOmega k p z (r • u) w=r • deformedOmega k p z u w := by
  unfold deformedOmega
  simp only [packetOmega_coefficient,packetBeta_formula,map_smul]
  simp [wedge,area,Complex.real_smul,Complex.mul_re,Complex.mul_im]
  ring

def sigmaCLM (k : ℂ) (p : Packet) (z v : H) : H→L[ℝ]ℂ :=
  ({toFun := fun u=>deformedOmega k p z u v,
    map_add' := fun u w=>sigma_add_left k p z u w v,
    map_smul' := fun r u=>sigma_real_smul_left k p z r u v} : H→ₗ[ℝ]ℂ).toContinuousLinearMap

theorem sigmaCLM_apply (k : ℂ) (p : Packet) (z u v : H) :
    sigmaCLM k p z v u=deformedOmega k p z u v := rfl

theorem sigmaCLM_smooth (k : ℂ) (p : Packet) (v : H) :
    ContDiffOn ℝ ∞ (fun z=>sigmaCLM k p z v) p.B := by
  apply contDiffOn_clm_apply.mpr
  intro u
  exact deformed_complex_smooth k p u v

#print axioms dsigma_closed
#print axioms dsigma_swap
#print axioms sigmaCLM_smooth
end ThomasYauDeform
