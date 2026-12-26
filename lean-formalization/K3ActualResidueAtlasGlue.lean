import K3ResidueGlue
noncomputable section
open Set Topology ThomasYauK3IFT ThomasYauTransitions ThomasYauAtlas ThomasYauCompact
namespace ThomasYauResidueTransition

def dEq : Kind→E→E→L[ℂ]ℂ
  | .W | .IW => dW
  | .Y | .IY => dY

def omega (k : ℂ) : Kind→E→E→E→ℂ
  | .W => fun p v w=>k*resW p v w
  | .Y => fun p v w=> -k*resY p v w
  | .IW => fun p v w=> Complex.I*k*resW p v w
  | .IY => fun p v w=> -Complex.I*k*resY p v w

theorem omega_WY (k : ℂ) (p v w : E) (hp : p.2.2≠0)
    (hz : fW p=0) (hv : dW p v=0) (hw : dW p w=0) :
    omega k .Y (wToY p) (fderiv ℂ wToY p v) (fderiv ℂ wToY p w)=omega k .W p v w := by
  simp only [omega,projective_residue_glue p v w hp hz hv hw]
  ring

theorem omega_IWIY (k : ℂ) (p v w : E) (hp : p.2.2≠0)
    (hz : fW p=0) (hv : dW p v=0) (hw : dW p w=0) :
    omega k .IY (wToY p) (fderiv ℂ wToY p v) (fderiv ℂ wToY p w)=omega k .IW p v w := by
  simp only [omega,projective_residue_glue p v w hp hz hv hw]
  ring

theorem omega_WIW (k : ℂ) (p v w : E) (hp : p.1≠0)
    (hz : fW p=0) (hv : dW p v=0) (hw : dW p w=0) :
    omega k .IW (crossW p) (fderiv ℂ crossW p v) (fderiv ℂ crossW p w)=omega k .W p v w := by
  simp only [omega,baseW_residue_glue p v w hp hz hv hw]
  ring_nf
  simp [Complex.I_sq]

theorem omega_YIY (k : ℂ) (p v w : E) (hp : p.1≠0)
    (hz : fY p=0) (hv : dY p v=0) (hw : dY p w=0) :
    omega k .IY (crossY p) (fderiv ℂ crossY p v) (fderiv ℂ crossY p w)=omega k .Y p v w := by
  simp only [omega,baseY_residue_glue p v w hp hz hv hw]
  ring_nf
  simp [Complex.I_sq]

-- These equalities refer to the actual quotient coordinates at an actual
-- point, not a separately chosen affine surface or formal chart label.
theorem actual_omega_WY (k : ℂ) (m : Model) (hw : m∈domain .W) (hy : m∈domain .Y) (v w : E)
    (hv : dEq .W (coord .W ⟨m,hw⟩).val v=0) (hww : dEq .W (coord .W ⟨m,hw⟩).val w=0) :
    omega k .Y (coord .Y ⟨m,hy⟩).val
      (fderiv ℂ wToY (coord .W ⟨m,hw⟩).val v) (fderiv ℂ wToY (coord .W ⟨m,hw⟩).val w)=
        omega k .W (coord .W ⟨m,hw⟩).val v w := by
  change omega k .Y (ThomasYauModelLocal.actualYZeroHomeo ⟨m,hy⟩).val _ _=_
  rw [actual_quotient_W_Y m hw hy]
  exact omega_WY k _ v w (W_last_ne m hw hy) (coord .W ⟨m,hw⟩).property hv hww

theorem actual_omega_IWIY (k : ℂ) (m : Model) (hw : m∈domain .IW) (hy : m∈domain .IY) (v w : E)
    (hv : dEq .IW (coord .IW ⟨m,hw⟩).val v=0) (hww : dEq .IW (coord .IW ⟨m,hw⟩).val w=0) :
    omega k .IY (coord .IY ⟨m,hy⟩).val
      (fderiv ℂ wToY (coord .IW ⟨m,hw⟩).val v) (fderiv ℂ wToY (coord .IW ⟨m,hw⟩).val w)=
        omega k .IW (coord .IW ⟨m,hw⟩).val v w := by
  change omega k .IY (ThomasYauModelLocal.actualInfinityYZeroHomeo ⟨m,hy⟩).val _ _=_
  rw [actual_quotient_infinity_W_Y m hw hy]
  exact omega_IWIY k _ v w (W_last_ne (swapHomeo m) hw hy) (coord .IW ⟨m,hw⟩).property hv hww

theorem actual_omega_WIW (k : ℂ) (m : Model) (hw : m∈domain .W) (hi : m∈domain .IW) (v w : E)
    (hv : dEq .W (coord .W ⟨m,hw⟩).val v=0) (hww : dEq .W (coord .W ⟨m,hw⟩).val w=0) :
    omega k .IW (coord .IW ⟨m,hi⟩).val
      (fderiv ℂ crossW (coord .W ⟨m,hw⟩).val v) (fderiv ℂ crossW (coord .W ⟨m,hw⟩).val w)=
        omega k .W (coord .W ⟨m,hw⟩).val v w := by
  change omega k .IW (ThomasYauModelLocal.actualInfinityWZeroHomeo ⟨m,hi⟩).val _ _=_
  rw [actual_quotient_W_infinity m hw hi]
  exact omega_WIW k _ v w (W_time_ne m hw hi) (coord .W ⟨m,hw⟩).property hv hww

theorem actual_omega_YIY (k : ℂ) (m : Model) (hy : m∈domain .Y) (hi : m∈domain .IY) (v w : E)
    (hv : dEq .Y (coord .Y ⟨m,hy⟩).val v=0) (hww : dEq .Y (coord .Y ⟨m,hy⟩).val w=0) :
    omega k .IY (coord .IY ⟨m,hi⟩).val
      (fderiv ℂ crossY (coord .Y ⟨m,hy⟩).val v) (fderiv ℂ crossY (coord .Y ⟨m,hy⟩).val w)=
        omega k .Y (coord .Y ⟨m,hy⟩).val v w := by
  change omega k .IY (ThomasYauModelLocal.actualInfinityYZeroHomeo ⟨m,hi⟩).val _ _=_
  rw [actual_quotient_Y_infinity m hy hi]
  exact omega_YIY k _ v w (Y_time_ne m hy hi) (coord .Y ⟨m,hy⟩).property hv hww

#print axioms actual_omega_WY
#print axioms actual_omega_IWIY
#print axioms actual_omega_WIW
#print axioms actual_omega_YIY
end ThomasYauResidueTransition
