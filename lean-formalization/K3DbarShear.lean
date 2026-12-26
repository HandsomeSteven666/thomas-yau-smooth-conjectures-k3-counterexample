import K3DbarSolve
noncomputable section
open scoped ContDiff Topology ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

def rhoPotential (R : ℝ) (t : ℂ) : ℂ :=
    (Complex.I*(Real.sqrt 3:ℂ)/(2*(Real.pi:ℂ)))*polarPrimitive rho R t

theorem rhoPotential_C1 (R : ℝ) : ContDiff ℝ 1 (rhoPotential R) :=
    contDiff_const.mul (polarPrimitive_C1 rho rho_smooth R)

theorem dbarEval_smul (a : ℂ) (L : ℂ→L[ℝ]ℂ) : dbarEval (a • L)=a*dbarEval L := by
  simp only [dbarEval_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem rhoPotential_dbar (R : ℝ) (t : ℂ) (hR : ‖t‖+1≤R) :
    dbarEval (fderiv ℝ (rhoPotential R) t)=Complex.I*(Real.sqrt 3:ℂ)*(rho t:ℂ) := by
  let a := Complex.I*(Real.sqrt 3:ℂ)/(2*(Real.pi:ℂ))
  have hd := (polarPrimitive_deriv rho rho_smooth R t).const_mul a
  have hD : fderiv ℝ (rhoPotential R) t=a • fderiv ℝ (polarPrimitive rho R) t := by
    rw [(show HasFDerivAt (rhoPotential R) (a • polarPrimitiveD rho R t) t from hd).fderiv,
      (polarPrimitive_deriv rho rho_smooth R t).fderiv]
  rw [hD,dbarEval_smul,actual_rho_dbar t R hR]
  dsimp [a]
  push_cast
  have hp : (Real.pi:ℂ)≠0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hp]
  ring

theorem complex_real_basis_C (L : ℂ→L[ℝ]ℂ) (u : ℂ) :
    L u=(u.re:ℂ)*L 1+(u.im:ℂ)*L Complex.I := by
  have he : u=u.re • (1:ℂ)+u.im • Complex.I := by
    simpa only [Complex.real_smul,mul_one] using (Complex.re_add_im u).symm
  conv_lhs => rw [he,map_add,map_smul,map_smul]
  rfl

theorem dbar_wedge_identity (L : ℂ→L[ℝ]ℂ) (u v : ℂ) :
    u*L v-v*L u=(-Complex.I)*dbarEval L*(area u v:ℂ) := by
  rw [complex_real_basis_C L u,complex_real_basis_C L v,dbarEval_apply]
  have hu : u=(u.re:ℂ)+(u.im:ℂ)*Complex.I := (Complex.re_add_im u).symm
  have hv : v=(v.re:ℂ)+(v.im:ℂ)*Complex.I := (Complex.re_add_im v).symm
  conv_lhs => lhs; rw [hu]
  conv_lhs => rhs; rw [hv]
  simp only [area,Complex.ofReal_sub,Complex.ofReal_mul]
  ring_nf
  rw [Complex.I_sq]
  ring

def rhoShear (R : ℝ) (z : H) : H := (z.1,z.2+rhoPotential R z.1)

def rhoShearInv (R : ℝ) (z : H) : H := (z.1,z.2-rhoPotential R z.1)

theorem rhoShear_C1 (R : ℝ) : ContDiff ℝ 1 (rhoShear R) :=
  contDiff_fst.prodMk (contDiff_snd.add ((rhoPotential_C1 R).comp contDiff_fst))

theorem rhoShearInv_C1 (R : ℝ) : ContDiff ℝ 1 (rhoShearInv R) :=
  contDiff_fst.prodMk (contDiff_snd.sub ((rhoPotential_C1 R).comp contDiff_fst))

def rhoShearHomeo (R : ℝ) : H ≃ₜ H where
  toFun := rhoShear R
  invFun := rhoShearInv R
  left_inv x := by simp [rhoShear,rhoShearInv]
  right_inv x := by simp [rhoShear,rhoShearInv]
  continuous_toFun := (rhoShear_C1 R).continuous
  continuous_invFun := (rhoShearInv_C1 R).continuous

def rhoShearD (R : ℝ) (x : H) : H→L[ℝ]H :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
    ((ContinuousLinearMap.snd ℝ ℂ ℂ)+
      (fderiv ℝ (rhoPotential R) x.1).comp (ContinuousLinearMap.fst ℝ ℂ ℂ))

theorem rhoShear_deriv (R : ℝ) (x : H) : HasFDerivAt (rhoShear R) (rhoShearD R x) x := by
  exact (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.prodMk
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.add
      (((rhoPotential_C1 R).differentiable (by norm_num) x.1).hasFDerivAt.comp x
        (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt))

theorem actual_rho_shear_wedge (R : ℝ) (x u v : H) (hR : ‖x.1‖+1≤R) :
    wedge (fderiv ℝ (rhoShear R) x u) (fderiv ℝ (rhoShear R) x v)=
      wedge u v+((Real.sqrt 3*rho x.1*area u.1 v.1:ℝ):ℂ) := by
  rw [(rhoShear_deriv R x).fderiv]
  let L := fderiv ℝ (rhoPotential R) x.1
  have hD (a : H) : rhoShearD R x a=(a.1,a.2+L a.1) := rfl
  rw [hD,hD]
  have he : wedge (u.1,u.2+L u.1) (v.1,v.2+L v.1)=
      wedge u v+(u.1*L v.1-v.1*L u.1) := by simp [wedge]; ring
  rw [he,dbar_wedge_identity,show dbarEval L=Complex.I*(Real.sqrt 3:ℂ)*(rho x.1:ℂ) from rhoPotential_dbar R x.1 hR]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

#print axioms rhoPotential_dbar
#print axioms actual_rho_shear_wedge
end ThomasYauDeform
