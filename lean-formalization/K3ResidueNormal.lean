import K3ResidueTransitionScalars
noncomputable section
open Set Function ThomasYauK3IFT
namespace ThomasYauResidueTransition

def row (a b c : ℂ) (v : E) : ℂ := a*v.1+b*v.2.1+c*v.2.2

theorem tangent_vol_zero (a b c : ℂ) (n v w : E) (ha : a≠0 ∨ b≠0 ∨ c≠0)
    (hn : row a b c n=0) (hv : row a b c v=0) (hw : row a b c w=0) :
    vol n v w=0 := by
  unfold row at hn hv hw
  rcases ha with h|h|h
  · apply (mul_eq_zero.mp (show a*vol n v w=0 from ?_)).resolve_left h
    unfold vol
    linear_combination (v.2.1*w.2.2-v.2.2*w.2.1)*hn -
      (n.2.1*w.2.2-n.2.2*w.2.1)*hv+(n.2.1*v.2.2-n.2.2*v.2.1)*hw
  · apply (mul_eq_zero.mp (show b*vol n v w=0 from ?_)).resolve_left h
    unfold vol
    linear_combination (v.2.2*w.1-v.1*w.2.2)*hn -
      (n.2.2*w.1-n.1*w.2.2)*hv+(n.2.2*v.1-n.1*v.2.2)*hw
  · apply (mul_eq_zero.mp (show c*vol n v w=0 from ?_)).resolve_left h
    unfold vol
    linear_combination (v.1*w.2.1-v.2.1*w.1)*hn -
      (n.1*w.2.1-n.2.1*w.1)*hv+(n.1*v.2.1-n.2.1*v.1)*hw

theorem vol_sub (n n' v w : E) : vol (n-n') v w=vol n v w-vol n' v w := by
  unfold vol; simp; ring

theorem vol_smul (k : ℂ) (n v w : E) : vol (k • n) v w=k*vol n v w := by
  unfold vol; simp; ring

theorem row_normal_independent (a b c : ℂ) (n n' v w : E)
    (hn : row a b c n=1) (hn' : row a b c n'=1) (hv : row a b c v=0) (hw : row a b c w=0) :
    vol n v w=vol n' v w := by
  have ha : a≠0 ∨ b≠0 ∨ c≠0 := by
    by_contra h
    push_neg at h
    simp [row,h.1,h.2.1,h.2.2] at hn
  have hsub : row a b c (n-n')=0 := by
    unfold row at *
    simp
    linear_combination hn-hn'
  have h := tangent_vol_zero a b c (n-n') v w ha hsub hv hw
  rwa [vol_sub,sub_eq_zero] at h

theorem dW_row (p v : E) : dW p v=row (-12*p.1^11) (-3*p.2.1^2) (2*p.2.2) v := by
  simp [dW,row,T,X,Y]; ring
theorem dY_row (p v : E) : dY p v=row (-12*p.1^11*p.2.2^3) (-3*p.2.1^2) (1-3*(p.1^12-1)*p.2.2^2) v := by
  simp [dY,row,T,X,Y]; ring

theorem W_normal_independent (p n n' v w : E)
    (hn : dW p n=1) (hn' : dW p n'=1) (hv : dW p v=0) (hw : dW p w=0) :
    vol n v w=vol n' v w := by
  simp only [dW_row] at *
  exact row_normal_independent _ _ _ n n' v w hn hn' hv hw

theorem Y_normal_independent (p n n' v w : E)
    (hn : dY p n=1) (hn' : dY p n'=1) (hv : dY p v=0) (hw : dY p w=0) :
    vol n v w=vol n' v w := by
  simp only [dY_row] at *
  exact row_normal_independent _ _ _ n n' v w hn hn' hv hw

#print axioms row_normal_independent
#print axioms W_normal_independent
#print axioms Y_normal_independent
end ThomasYauResidueTransition
