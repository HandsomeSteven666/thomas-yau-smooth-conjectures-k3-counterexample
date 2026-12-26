import K3ResidueConormal
import K3ResidueNormal
noncomputable section
open Set Topology ThomasYauK3IFT ThomasYauTransitions ThomasYauAtlas
namespace ThomasYauResidueTransition
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def normal (d : E→L[ℂ]ℂ) : E := if h : ∃ n, d n=1 then Classical.choose h else 0
theorem normal_one (d : E→L[ℂ]ℂ) (h : ∃ n, d n=1) : d (normal d)=1 := by
  unfold normal
  rw [dif_pos h]
  exact Classical.choose_spec h
theorem normal_range (d : E→L[ℂ]ℂ) (h : LinearMap.range d.toLinearMap=⊤) : d (normal d)=1 :=
  normal_one d ((LinearMap.range_eq_top.mp h) 1)

def resW (p v w : E) : ℂ := vol (normal (dW p)) v w
def resY (p v w : E) : ℂ := vol (normal (dY p)) v w

theorem W_represent (p n v w : E) (hp : fW p=0) (hn : dW p n=1) (hv : dW p v=0) (hw : dW p w=0) :
    resW p v w=vol n v w :=
  W_normal_independent _ _ _ _ _ (normal_range _ (W_regular p hp)) hn hv hw
theorem Y_represent (p n v w : E) (hp : fY p=0) (hn : dY p n=1) (hv : dY p v=0) (hw : dY p w=0) :
    resY p v w=vol n v w :=
  Y_normal_independent _ _ _ _ _ (normal_range _ (Y_regular p hp)) hn hv hw

theorem projective_residue_glue (p v w : E) (hp : p.2.2≠0) (hz : fW p=0)
    (hv : dW p v=0) (hw : dW p w=0) :
    resY (wToY p) (fderiv ℂ wToY p v) (fderiv ℂ wToY p w)= -resW p v w := by
  let n := normal (dW p)
  let L := fderiv ℂ wToY p
  let a := p.2.2⁻¹^3
  have ha : a≠0 := pow_ne_zero _ (inv_ne_zero hp)
  have hn : dW p n=1 := normal_range _ (W_regular p hz)
  have hz' : fY (wToY p)=0 := by rw [projective_equation_factor p hp,hz,mul_zero]
  have hv' : dY (wToY p) (L v)=0 := by rw [projective_conormal p v hp hz,hv,mul_zero]
  have hw' : dY (wToY p) (L w)=0 := by rw [projective_conormal p w hp hz,hw,mul_zero]
  have hn' : dY (wToY p) (a⁻¹ • L n)=1 := by
    rw [map_smul,projective_conormal p n hp hz,hn,mul_one]
    exact inv_mul_cancel₀ ha
  rw [Y_represent _ _ _ _ hz' hn' hv' hw',vol_smul,actual_projective_volume p n v w hp]
  change a⁻¹ * (-a*vol n v w)= -vol n v w
  rw [←mul_assoc, mul_neg,inv_mul_cancel₀ ha,neg_one_mul]

theorem baseW_residue_glue (p v w : E) (hp : p.1≠0) (hz : fW p=0)
    (hv : dW p v=0) (hw : dW p w=0) :
    resW (crossW p) (fderiv ℂ crossW p v) (fderiv ℂ crossW p w)= -Complex.I*resW p v w := by
  let n := normal (dW p)
  let L := fderiv ℂ crossW p
  let a := -p.1⁻¹^12
  have ha : a≠0 := neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hp))
  have hn : dW p n=1 := normal_range _ (W_regular p hz)
  have hz' : fW (crossW p)=0 := by rw [baseW_equation_factor p hp,hz,mul_zero]
  have hv' : dW (crossW p) (L v)=0 := by rw [baseW_conormal p v hp hz,hv,mul_zero]
  have hw' : dW (crossW p) (L w)=0 := by rw [baseW_conormal p w hp hz,hw,mul_zero]
  have hn' : dW (crossW p) (a⁻¹ • L n)=1 := by
    rw [map_smul,baseW_conormal p n hp hz,hn,mul_one]
    exact inv_mul_cancel₀ ha
  rw [W_represent _ _ _ _ hz' hn' hv' hw',vol_smul,actual_baseW_volume p n v w hp]
  change a⁻¹ * (Complex.I*p.1⁻¹^12*vol n v w)= -Complex.I*vol n v w
  have he : Complex.I*p.1⁻¹^12=(-Complex.I)*a := by simp [a]
  rw [he]
  calc a⁻¹ * (-Complex.I*a*vol n v w) = (-Complex.I)*(a⁻¹*a)*vol n v w := by ring
    _ = _ := by rw [inv_mul_cancel₀ ha,mul_one]

theorem baseY_residue_glue (p v w : E) (hp : p.1≠0) (hz : fY p=0)
    (hv : dY p v=0) (hw : dY p w=0) :
    resY (crossY p) (fderiv ℂ crossY p v) (fderiv ℂ crossY p w)= -Complex.I*resY p v w := by
  let n := normal (dY p)
  let L := fderiv ℂ crossY p
  let a := -Complex.I*p.1^6
  have ha : a≠0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero _ hp)
  have hn : dY p n=1 := normal_range _ (Y_regular p hz)
  have hz' : fY (crossY p)=0 := by rw [baseY_equation_factor p hp,hz,mul_zero]
  have hv' : dY (crossY p) (L v)=0 := by rw [baseY_conormal p v hp hz,hv,mul_zero]
  have hw' : dY (crossY p) (L w)=0 := by rw [baseY_conormal p w hp hz,hw,mul_zero]
  have hn' : dY (crossY p) (a⁻¹ • L n)=1 := by
    rw [map_smul,baseY_conormal p n hp hz,hn,mul_one]
    exact inv_mul_cancel₀ ha
  rw [Y_represent _ _ _ _ hz' hn' hv' hw',vol_smul,actual_baseY_volume p n v w hp]
  change a⁻¹ * (-p.1^6*vol n v w)= -Complex.I*vol n v w
  have he : -p.1^6=(-Complex.I)*a := by simp [a,←mul_assoc,Complex.I_sq]
  rw [he]
  calc a⁻¹ * (-Complex.I*a*vol n v w) = (-Complex.I)*(a⁻¹*a)*vol n v w := by ring
    _ = _ := by rw [inv_mul_cancel₀ ha,mul_one]

#print axioms projective_residue_glue
#print axioms baseW_residue_glue
#print axioms baseY_residue_glue
end ThomasYauResidueTransition
