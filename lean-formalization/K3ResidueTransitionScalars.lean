import K3DarbouxMaximalAtlas
noncomputable section
open scoped ContDiff
open Set Topology ThomasYauK3IFT ThomasYauTransitions ThomasYauAtlas
namespace ThomasYauResidueTransition

-- Equation multipliers on the genuine rational ambient coordinate changes,
-- not merely on the zero set. These identify the conormal transformations.
theorem projective_equation_factor (p : E) (h : p.2.2≠0) :
    fY (wToY p)=p.2.2⁻¹^3*fW p := by
  rcases p with ⟨t,x,y⟩
  simp [fW,fY,wToY]
  field_simp [h]
  ring

theorem baseW_equation_factor (p : E) (h : p.1≠0) :
    fW (crossW p)= -p.1⁻¹^12*fW p := by
  rcases p with ⟨t,x,y⟩
  simp [fW,crossW]
  field_simp [h]
  ring_nf
  simp [Complex.I_sq]

theorem baseY_equation_factor (p : E) (h : p.1≠0) :
    fY (crossY p)= -Complex.I*p.1^6*fY p := by
  rcases p with ⟨t,z,w⟩
  simp [fY,crossY]
  field_simp [h]
  ring_nf
  simp [pow_succ,Complex.I_sq]
  ring

-- Explicit ambient determinant (volume evaluated on three actual vectors).
def vol (a b c : E) : ℂ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  b.1*(a.2.1*c.2.2-a.2.2*c.2.1) +
  c.1*(a.2.1*b.2.2-a.2.2*b.2.1)

-- Rational Jacobian matrices, applied to a vector.
def W_to_Y_D (p v : E) : E :=
  (v.1,v.2.1/p.2.2-p.2.1*v.2.2/p.2.2^2,-v.2.2/p.2.2^2)
def baseW_D (p v : E) : E :=
  (-v.1/p.1^2,4*p.2.1*v.1/p.1^5-v.2.1/p.1^4,
     Complex.I*(v.2.2/p.1^6-6*p.2.2*v.1/p.1^7))
def baseY_D (p v : E) : E :=
  (-v.1/p.1^2,Complex.I*(2*p.1*v.1*p.2.1+p.1^2*v.2.1),
     -Complex.I*(6*p.1^5*v.1*p.2.2+p.1^6*v.2.2))

theorem projective_vol_factor (p a b c : E) (h : p.2.2≠0) :
    vol (W_to_Y_D p a) (W_to_Y_D p b) (W_to_Y_D p c)=
      -p.2.2⁻¹^3*vol a b c := by
  unfold vol W_to_Y_D
  dsimp
  field_simp [h]
  ring

theorem baseW_vol_factor (p a b c : E) (h : p.1≠0) :
    vol (baseW_D p a) (baseW_D p b) (baseW_D p c)=
      Complex.I*p.1⁻¹^12*vol a b c := by
  unfold vol baseW_D
  dsimp
  rw [inv_pow,← div_eq_mul_inv]
  field_simp [h]
  have hh : p.1^46*p.1⁻¹^46=1 := by rw [←mul_pow,mul_inv_cancel₀ h,one_pow]
  linear_combination Complex.I*(a.1*(b.2.1*c.2.2-b.2.2*c.2.1)-
      b.1*(a.2.1*c.2.2-a.2.2*c.2.1)+c.1*(a.2.1*b.2.2-a.2.2*b.2.1))*hh

theorem baseY_vol_factor (p a b c : E) (h : p.1≠0) :
    vol (baseY_D p a) (baseY_D p b) (baseY_D p c)=
      -p.1^6*vol a b c := by
  unfold vol baseY_D
  dsimp
  field_simp [h]
  ring_nf
  simp [Complex.I_sq]
  ring

#print axioms projective_equation_factor
#print axioms baseW_equation_factor
#print axioms baseY_equation_factor
#print axioms projective_vol_factor
#print axioms baseW_vol_factor
#print axioms baseY_vol_factor
end ThomasYauResidueTransition
