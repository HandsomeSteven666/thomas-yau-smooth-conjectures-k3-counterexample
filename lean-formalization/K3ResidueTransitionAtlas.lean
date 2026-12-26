import K3ResiduePacketOverlap
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCompact ThomasYauTransitions
namespace ThomasYauResidueTransition

structure ResidueTransition (k : ℂ) (i j : Kind) where
  U : Set E
  R : E→E
  openU : IsOpen U
  smoothR : ContDiffOn ℂ ∞ R U
  coords : ∀ (m : Model) (hi : m∈domain i) (hj : m∈domain j),
    (coord i ⟨m,hi⟩).val∈U ∧ R (coord i ⟨m,hi⟩).val=(coord j ⟨m,hj⟩).val
  tangent : ∀ (m : Model) (hi : m∈domain i) (hj : m∈domain j) (v : E),
    dEq j (coord j ⟨m,hj⟩).val (fderiv ℂ R (coord i ⟨m,hi⟩).val v)=0 ↔
      dEq i (coord i ⟨m,hi⟩).val v=0
  res : ∀ (m : Model) (hi : m∈domain i) (hj : m∈domain j) (v w : E),
    dEq i (coord i ⟨m,hi⟩).val v=0 →
    dEq i (coord i ⟨m,hi⟩).val w=0 →
    omega k j (coord j ⟨m,hj⟩).val
      (fderiv ℂ R (coord i ⟨m,hi⟩).val v) (fderiv ℂ R (coord i ⟨m,hi⟩).val w)=
      omega k i (coord i ⟨m,hi⟩).val v w

theorem open_last : IsOpen lastNonzero := isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const
theorem open_time : IsOpen tNonzero := isOpen_ne_fun continuous_fst continuous_const

def residue_WY (k : ℂ) : ResidueTransition k .W .Y where
  U := lastNonzero
  R := wToY
  openU := open_last
  smoothR := contDiff_wToY.of_le (by simp)
  coords m hw hy := ⟨W_last_ne m hw hy,(actual_quotient_W_Y m hw hy).symm⟩
  tangent m hw hy v := by
    change dY (ThomasYauModelLocal.actualYZeroHomeo ⟨m,hy⟩).val _=0 ↔ _
    rw [actual_quotient_W_Y m hw hy]
    change dY (wToY (coord .W ⟨m,hw⟩).val) (fderiv ℂ wToY (coord .W ⟨m,hw⟩).val v)=0 ↔ dW (coord .W ⟨m,hw⟩).val v=0
    rw [projective_conormal (coord .W ⟨m,hw⟩).val v (W_last_ne m hw hy) (coord .W ⟨m,hw⟩).property]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (inv_ne_zero (W_last_ne m hw hy))))
  res := actual_omega_WY k

def residue_IWIY (k : ℂ) : ResidueTransition k .IW .IY where
  U := lastNonzero
  R := wToY
  openU := open_last
  smoothR := contDiff_wToY.of_le (by simp)
  coords m hw hy := ⟨W_last_ne (swapHomeo m) hw hy,(actual_quotient_infinity_W_Y m hw hy).symm⟩
  tangent m hw hy v := by
    change dY (ThomasYauModelLocal.actualInfinityYZeroHomeo ⟨m,hy⟩).val _=0 ↔ _
    rw [actual_quotient_infinity_W_Y m hw hy]
    change dY (wToY (coord .IW ⟨m,hw⟩).val) (fderiv ℂ wToY (coord .IW ⟨m,hw⟩).val v)=0 ↔ dW (coord .IW ⟨m,hw⟩).val v=0
    rw [projective_conormal (coord .IW ⟨m,hw⟩).val v (W_last_ne (swapHomeo m) hw hy) (coord .IW ⟨m,hw⟩).property]
    exact mul_eq_zero.trans (or_iff_right (pow_ne_zero _ (inv_ne_zero (W_last_ne (swapHomeo m) hw hy))))
  res := actual_omega_IWIY k

def residue_WIW (k : ℂ) : ResidueTransition k .W .IW where
  U := tNonzero
  R := crossW
  openU := open_time
  smoothR := contDiff_crossW.of_le (by simp)
  coords m hw hi := ⟨W_time_ne m hw hi,(actual_quotient_W_infinity m hw hi).symm⟩
  tangent m hw hi v := by
    change dW (ThomasYauModelLocal.actualInfinityWZeroHomeo ⟨m,hi⟩).val _=0 ↔ _
    rw [actual_quotient_W_infinity m hw hi]
    change dW (crossW (coord .W ⟨m,hw⟩).val) (fderiv ℂ crossW (coord .W ⟨m,hw⟩).val v)=0 ↔ dW (coord .W ⟨m,hw⟩).val v=0
    rw [baseW_conormal (coord .W ⟨m,hw⟩).val v (W_time_ne m hw hi) (coord .W ⟨m,hw⟩).property]
    exact mul_eq_zero.trans (or_iff_right (neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero (W_time_ne m hw hi)))))
  res := actual_omega_WIW k

def residue_YIY (k : ℂ) : ResidueTransition k .Y .IY where
  U := tNonzero
  R := crossY
  openU := open_time
  smoothR := contDiff_crossY.of_le (by simp)
  coords m hy hi := ⟨Y_time_ne m hy hi,(actual_quotient_Y_infinity m hy hi).symm⟩
  tangent m hy hi v := by
    change dY (ThomasYauModelLocal.actualInfinityYZeroHomeo ⟨m,hi⟩).val _=0 ↔ _
    rw [actual_quotient_Y_infinity m hy hi]
    change dY (crossY (coord .Y ⟨m,hy⟩).val) (fderiv ℂ crossY (coord .Y ⟨m,hy⟩).val v)=0 ↔ dY (coord .Y ⟨m,hy⟩).val v=0
    rw [baseY_conormal (coord .Y ⟨m,hy⟩).val v (Y_time_ne m hy hi) (coord .Y ⟨m,hy⟩).property]
    exact mul_eq_zero.trans (or_iff_right (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (pow_ne_zero _ (Y_time_ne m hy hi))))
  res := actual_omega_YIY k

def residue_refl (k : ℂ) (i : Kind) : ResidueTransition k i i where
  U := univ
  R := id
  openU := isOpen_univ
  smoothR := contDiff_id.contDiffOn
  coords _ _ _ := ⟨trivial,rfl⟩
  tangent _ _ _ _ := by rw [fderiv_id]; rfl
  res _ _ _ _ _ _ _ := by rw [fderiv_id]; rfl

theorem inverse_derivative_pair (R S : E→E) (U V : Set E)
    (hU : IsOpen U) (hV : IsOpen V) (hR : ContDiffOn ℂ ∞ R U) (hS : ContDiffOn ℂ ∞ S V)
    (hleft : ∀ x∈U, S (R x)=x) (x : E) (hx : x∈U) (hy : R x∈V) :
    (∀ v, fderiv ℂ S (R x) (fderiv ℂ R x v)=v) ∧
    (∀ v, fderiv ℂ R x (fderiv ℂ S (R x) v)=v) := by
  have h₁ := (hR.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have h₂ := (hS.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hcomp := h₂.hasFDerivAt.comp x h₁.hasFDerivAt
  have he : S∘R =ᶠ[𝓝 x] id := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact hleft y hy
  have hEq := (hcomp.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id x)
  have hL : ∀ v, fderiv ℂ S (R x) (fderiv ℂ R x v)=v := fun v=> congrArg (fun L : E→L[ℂ]E=>L v) hEq
  have hInj : Injective (fderiv ℂ R x) := (show LeftInverse (fderiv ℂ S (R x)) (fderiv ℂ R x) from hL).injective
  have hSurj : Surjective (fderiv ℂ R x) := LinearMap.surjective_of_injective (f:= (fderiv ℂ R x).toLinearMap) hInj
  refine ⟨hL,?_⟩
  intro v
  obtain ⟨w,rfl⟩ := hSurj v
  rw [hL]

def residue_inverse {k : ℂ} {i j : Kind} (F : ResidueTransition k i j)
    (V : Set E) (S : E→E) (hV : IsOpen V) (hS : ContDiffOn ℂ ∞ S V)
    (hleft : ∀ x∈F.U, S (F.R x)=x)
    (hcoord : ∀ (m : Model) (hj : m∈domain j) (hi : m∈domain i),
      (coord j ⟨m,hj⟩).val∈V ∧ S (coord j ⟨m,hj⟩).val=(coord i ⟨m,hi⟩).val) :
    ResidueTransition k j i where
  U := V
  R := S
  openU := hV
  smoothR := hS
  coords := hcoord
  tangent m hj hi v := by
    obtain ⟨hx,he⟩ := F.coords m hi hj
    obtain ⟨hy,_⟩ := hcoord m hj hi
    have hpair := inverse_derivative_pair F.R S F.U V F.openU hV F.smoothR hS hleft
      (coord i ⟨m,hi⟩).val hx (he.symm ▸ hy)
    rw [he] at hpair
    rw [←F.tangent m hi hj,hpair.2]
  res m hj hi v w hv hw := by
    obtain ⟨hx,he⟩ := F.coords m hi hj
    obtain ⟨hy,_⟩ := hcoord m hj hi
    have hpair := inverse_derivative_pair F.R S F.U V F.openU hV F.smoothR hS hleft
      (coord i ⟨m,hi⟩).val hx (he.symm ▸ hy)
    rw [he] at hpair
    have hv' : dEq i (coord i ⟨m,hi⟩).val (fderiv ℂ S (coord j ⟨m,hj⟩).val v)=0 := by
      rw [←F.tangent m hi hj,hpair.2]; exact hv
    have hw' : dEq i (coord i ⟨m,hi⟩).val (fderiv ℂ S (coord j ⟨m,hj⟩).val w)=0 := by
      rw [←F.tangent m hi hj,hpair.2]; exact hw
    have hres := F.res m hi hj _ _ hv' hw'
    rw [hpair.2,hpair.2] at hres
    exact hres.symm

#print axioms residue_WY
#print axioms residue_IWIY
#print axioms residue_WIW
#print axioms residue_YIY
#print axioms residue_inverse
end ThomasYauResidueTransition
