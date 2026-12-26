import K3DeformBaseBump
noncomputable section
open scoped ContDiff Topology
open Set Filter Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauTransitions ThomasYauResidueTransition ThomasYauCompact
namespace ThomasYauDeform

def density : Kind→ℂ→ℝ
  | .W | .Y => rho
  | .IW | .IY => rhoInv

def beta (i : Kind) (p v w : E) : ℝ := density i p.1*area v.1 w.1

theorem beta_WY (p v w : E) (hp : p.2.2≠0) :
    beta .Y (wToY p) (fderiv ℂ wToY p v) (fderiv ℂ wToY p w)=beta .W p v w := by
  rw [(projective_derivative p hp).fderiv,projectiveL_apply,projectiveL_apply]
  rfl

theorem beta_IWIY (p v w : E) (hp : p.2.2≠0) :
    beta .IY (wToY p) (fderiv ℂ wToY p v) (fderiv ℂ wToY p w)=beta .IW p v w := by
  rw [(projective_derivative p hp).fderiv,projectiveL_apply,projectiveL_apply]
  rfl

theorem beta_WIW (p v w : E) (hp : p.1≠0) :
    beta .IW (crossW p) (fderiv ℂ crossW p v) (fderiv ℂ crossW p w)=beta .W p v w := by
  rw [(baseW_derivative p hp).fderiv,baseWL_apply,baseWL_apply]
  change rhoInv p.1⁻¹*area (-v.1/p.1^2) (-w.1/p.1^2)=rho p.1*area v.1 w.1
  rw [show -v.1/p.1^2= -(p.1^2)⁻¹*v.1 from by ring,show -w.1/p.1^2= -(p.1^2)⁻¹*w.1 from by ring]
  exact rho_inverse_area p.1 v.1 w.1 hp

theorem beta_YIY (p v w : E) (hp : p.1≠0) :
    beta .IY (crossY p) (fderiv ℂ crossY p v) (fderiv ℂ crossY p w)=beta .Y p v w := by
  rw [(baseY_derivative p hp).fderiv,baseYL_apply,baseYL_apply]
  change rhoInv p.1⁻¹*area (-v.1/p.1^2) (-w.1/p.1^2)=rho p.1*area v.1 w.1
  rw [show -v.1/p.1^2= -(p.1^2)⁻¹*v.1 from by ring,show -w.1/p.1^2= -(p.1^2)⁻¹*w.1 from by ring]
  exact rho_inverse_area p.1 v.1 w.1 hp

def BaseCompatible {k : ℂ} {i j : Kind} (F : ResidueTransition k i j) : Prop :=
  ∀ (m : Model) (hi : m∈domain i) (hj : m∈domain j) (v w : E),
    beta j (coord j ⟨m,hj⟩).val
      (fderiv ℂ F.R (coord i ⟨m,hi⟩).val v) (fderiv ℂ F.R (coord i ⟨m,hi⟩).val w)=
      beta i (coord i ⟨m,hi⟩).val v w

theorem compatible_WY (k : ℂ) : BaseCompatible (residue_WY k) := by
  intro m hw hy v w
  change beta .Y (ThomasYauModelLocal.actualYZeroHomeo ⟨m,hy⟩).val _ _=_
  rw [actual_quotient_W_Y m hw hy]
  exact beta_WY _ v w (W_last_ne m hw hy)

theorem compatible_IWIY (k : ℂ) : BaseCompatible (residue_IWIY k) := by
  intro m hw hy v w
  change beta .IY (ThomasYauModelLocal.actualInfinityYZeroHomeo ⟨m,hy⟩).val _ _=_
  rw [actual_quotient_infinity_W_Y m hw hy]
  exact beta_IWIY _ v w (W_last_ne (swapHomeo m) hw hy)

theorem compatible_WIW (k : ℂ) : BaseCompatible (residue_WIW k) := by
  intro m hw hi v w
  change beta .IW (ThomasYauModelLocal.actualInfinityWZeroHomeo ⟨m,hi⟩).val _ _=_
  rw [actual_quotient_W_infinity m hw hi]
  exact beta_WIW _ v w (W_time_ne m hw hi)

theorem compatible_YIY (k : ℂ) : BaseCompatible (residue_YIY k) := by
  intro m hy hi v w
  change beta .IY (ThomasYauModelLocal.actualInfinityYZeroHomeo ⟨m,hi⟩).val _ _=_
  rw [actual_quotient_Y_infinity m hy hi]
  exact beta_YIY _ v w (Y_time_ne m hy hi)

theorem compatible_refl (k : ℂ) (i : Kind) : BaseCompatible (residue_refl k i) := by
  intro m hi _ v w
  change beta i _ (fderiv ℂ id _ v) (fderiv ℂ id _ w)=_
  rw [fderiv_id]
  rfl

theorem compatible_inverse {k : ℂ} {i j : Kind} (F : ResidueTransition k i j)
    (V : Set E) (S : E→E) (hV : IsOpen V) (hS : ContDiffOn ℂ ∞ S V)
    (hleft : ∀ x∈F.U, S (F.R x)=x)
    (hcoord : ∀ (m : Model) (hj : m∈domain j) (hi : m∈domain i),
      (coord j ⟨m,hj⟩).val∈V ∧ S (coord j ⟨m,hj⟩).val=(coord i ⟨m,hi⟩).val)
    (hF : BaseCompatible F) : BaseCompatible (residue_inverse F V S hV hS hleft hcoord) := by
  intro m hj hi v w
  obtain ⟨hx,he⟩ := F.coords m hi hj
  obtain ⟨hy,_⟩ := hcoord m hj hi
  have hp := inverse_derivative_pair F.R S F.U V F.openU hV F.smoothR hS hleft
    (coord i ⟨m,hi⟩).val hx (he.symm ▸ hy)
  rw [he] at hp
  have hh := hF m hi hj (fderiv ℂ S (coord j ⟨m,hj⟩).val v) (fderiv ℂ S (coord j ⟨m,hj⟩).val w)
  rw [hp.2,hp.2] at hh
  exact hh.symm

theorem compatible_trans {k : ℂ} {i j l : Kind} (F : ResidueTransition k i j) (G : ResidueTransition k j l)
    (hmid : ∀ m, m∈domain i→m∈domain l→m∈domain j)
    (hF : BaseCompatible F) (hG : BaseCompatible G) : BaseCompatible (residue_trans F G hmid) := by
  intro m hi hl v w
  have hj := hmid m hi hl
  change beta l (coord l ⟨m,hl⟩).val (fderiv ℂ (G.R∘F.R) (coord i ⟨m,hi⟩).val v)
    (fderiv ℂ (G.R∘F.R) (coord i ⟨m,hi⟩).val w)=_
  rw [transition_comp_deriv F G m hi hj hl v,transition_comp_deriv F G m hi hj hl w,
    hG m hj hl,hF m hi hj]

theorem compatible_YW (k : ℂ) : BaseCompatible (residue_YW k) := by
  unfold residue_YW
  apply compatible_inverse
  exact compatible_WY k
theorem compatible_IYIW (k : ℂ) : BaseCompatible (residue_IYIW k) := by
  unfold residue_IYIW
  apply compatible_inverse
  exact compatible_IWIY k
theorem compatible_IWW (k : ℂ) : BaseCompatible (residue_IWW k) := by
  unfold residue_IWW
  apply compatible_inverse
  exact compatible_WIW k
theorem compatible_IYY (k : ℂ) : BaseCompatible (residue_IYY k) := by
  unfold residue_IYY
  apply compatible_inverse
  exact compatible_YIY k

theorem all_base_compatible (k : ℂ) (i j : Kind) : BaseCompatible (all_residue_transitions k i j) := by
  cases i <;> cases j
  · exact compatible_refl k _
  · exact compatible_WY k
  · exact compatible_WIW k
  · exact compatible_trans (i:=.W) (j:=.IW) (l:=.IY) _ _ (fun m hw hy=>(cross_diag_W m hw hy).2) (compatible_WIW k) (compatible_IWIY k)
  · exact compatible_YW k
  · exact compatible_refl k _
  · exact compatible_trans (i:=.Y) (j:=.IY) (l:=.IW) _ _ (fun m hy hw=>(cross_diag_Y m hy hw).2) (compatible_YIY k) (compatible_IYIW k)
  · exact compatible_YIY k
  · exact compatible_IWW k
  · exact compatible_trans (i:=.IW) (j:=.W) (l:=.Y) _ _ (fun m hw hy=>(cross_diag_Y m hy hw).1) (compatible_IWW k) (compatible_WY k)
  · exact compatible_refl k _
  · exact compatible_IWIY k
  · exact compatible_trans (i:=.IY) (j:=.Y) (l:=.W) _ _ (fun m hy hw=>(cross_diag_W m hw hy).1) (compatible_IYY k) (compatible_YW k)
  · exact compatible_IYY k
  · exact compatible_IYIW k
  · exact compatible_refl k _

#print axioms all_base_compatible
end ThomasYauDeform
