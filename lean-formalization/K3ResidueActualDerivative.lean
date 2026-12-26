import K3ResidueTransitionScalars
noncomputable section
open scoped ContDiff
open Set Filter Topology ThomasYauK3IFT ThomasYauTransitions ThomasYauAtlas
namespace ThomasYauResidueTransition
set_option linter.unnecessarySeqFocus false

def projectiveL (p : E) : E→L[ℂ]E :=
  T.prod (((p.2.2⁻¹ • X)-(p.2.1/p.2.2^2) • Y).prod (-(p.2.2^2)⁻¹ • Y))
def baseWL (p : E) : E→L[ℂ]E :=
  (-(p.1^2)⁻¹ • T).prod
    (((4*p.2.1/p.1^5) • T-(p.1^4)⁻¹ • X).prod
      ((Complex.I/p.1^6) • Y-(6*Complex.I*p.2.2/p.1^7) • T))
def baseYL (p : E) : E→L[ℂ]E :=
  (-(p.1^2)⁻¹ • T).prod
    (((2*Complex.I*p.1*p.2.1) • T+(Complex.I*p.1^2) • X).prod
      ((-6*Complex.I*p.1^5*p.2.2) • T-(Complex.I*p.1^6) • Y))

theorem projectiveL_apply (p v : E) : projectiveL p v=W_to_Y_D p v := by
  simp [projectiveL,W_to_Y_D,T,X,Y,div_eq_mul_inv]
  constructor <;> ring
theorem baseWL_apply (p v : E) : baseWL p v=baseW_D p v := by
  simp [baseWL,baseW_D,T,X,Y,div_eq_mul_inv]
  constructor <;> (ring_nf <;> trivial)
theorem baseYL_apply (p v : E) : baseYL p v=baseY_D p v := by
  simp [baseYL,baseY_D,T,X,Y,div_eq_mul_inv]
  constructor <;> (ring_nf <;> trivial)

theorem projective_derivative (p : E) (hp : p.2.2≠0) :
    HasFDerivAt wToY (projectiveL p) p := by
  have hy := Y.hasFDerivAt (x:=p)
  have hi := (hasDerivAt_inv (show Y p≠0 from hp)).hasFDerivAt.comp p hy
  have hx := X.hasFDerivAt (x:=p)
  have ht := T.hasFDerivAt (x:=p)
  have hd := ht.prodMk ((hx.mul hi).prodMk hi)
  refine (hd.congr_of_eventuallyEq (show wToY =ᶠ[𝓝 p] _ from Filter.Eventually.of_forall (fun q=>by simp [wToY,T,X,Y,div_eq_mul_inv]))).congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp [projectiveL,T,X,Y,div_eq_mul_inv]
  ring_nf
  trivial

theorem baseW_derivative (p : E) (hp : p.1≠0) :
    HasFDerivAt crossW (baseWL p) p := by
  have ht := T.hasFDerivAt (x:=p)
  have hi := (hasDerivAt_inv (show T p≠0 from hp)).hasFDerivAt.comp p ht
  have h4 := (hasDerivAt_pow 4 (T p)⁻¹).hasFDerivAt.comp p hi
  have h6 := (hasDerivAt_pow 6 (T p)⁻¹).hasFDerivAt.comp p hi
  have hx := X.hasFDerivAt (x:=p)
  have hy := Y.hasFDerivAt (x:=p)
  have hd := hi.prodMk ((h4.neg.mul hx).prodMk ((h6.const_mul Complex.I).mul hy))
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp [baseWL,T,X,Y,div_eq_mul_inv]
  constructor <;> field_simp [hp] <;> ring_nf
  all_goals trivial

theorem baseY_derivative (p : E) (hp : p.1≠0) :
    HasFDerivAt crossY (baseYL p) p := by
  have ht := T.hasFDerivAt (x:=p)
  have hi := (hasDerivAt_inv (show T p≠0 from hp)).hasFDerivAt.comp p ht
  have h2 := (hasDerivAt_pow 2 (T p)).hasFDerivAt.comp p ht
  have h6 := (hasDerivAt_pow 6 (T p)).hasFDerivAt.comp p ht
  have hx := X.hasFDerivAt (x:=p)
  have hy := Y.hasFDerivAt (x:=p)
  have hd := hi.prodMk (((h2.const_mul Complex.I).mul hx).prodMk ((h6.const_mul (-Complex.I)).mul hy))
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro v
  simp [baseYL,T,X,Y,div_eq_mul_inv]
  constructor <;> ring_nf
  all_goals trivial

theorem actual_projective_volume (p a b c : E) (hp : p.2.2≠0) :
    vol (fderiv ℂ wToY p a) (fderiv ℂ wToY p b) (fderiv ℂ wToY p c)=
      -p.2.2⁻¹^3*vol a b c := by
  rw [(projective_derivative p hp).fderiv]
  simp only [projectiveL_apply]
  exact projective_vol_factor p a b c hp

theorem actual_baseW_volume (p a b c : E) (hp : p.1≠0) :
    vol (fderiv ℂ crossW p a) (fderiv ℂ crossW p b) (fderiv ℂ crossW p c)=
      Complex.I*p.1⁻¹^12*vol a b c := by
  rw [(baseW_derivative p hp).fderiv]
  simp only [baseWL_apply]
  exact baseW_vol_factor p a b c hp

theorem actual_baseY_volume (p a b c : E) (hp : p.1≠0) :
    vol (fderiv ℂ crossY p a) (fderiv ℂ crossY p b) (fderiv ℂ crossY p c)=
      -p.1^6*vol a b c := by
  rw [(baseY_derivative p hp).fderiv]
  simp only [baseYL_apply]
  exact baseY_vol_factor p a b c hp

#print axioms actual_projective_volume
#print axioms actual_baseW_volume
#print axioms actual_baseY_volume
end ThomasYauResidueTransition
