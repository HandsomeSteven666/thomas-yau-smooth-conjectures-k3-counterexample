import K3AtlasOverlap
noncomputable section
open scoped ContDiff
open Set Topology ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauTransitions
namespace ThomasYauAtlas

inductive Kind where | W | Y | IW | IY deriving DecidableEq
def domain : Kind → Set Model
  | .W => finiteAffineDomain
  | .Y => finiteYDomain
  | .IW => infinityAffineDomain
  | .IY => infinityYDomain
def equation : Kind → E → ℂ
  | .W | .IW => fW
  | .Y | .IY => fY
def coord : (k : Kind) → domain k ≃ₜ {q : E // equation k q=0}
  | .W => actualWZeroHomeo
  | .Y => actualYZeroHomeo
  | .IW => actualInfinityWZeroHomeo
  | .IY => actualInfinityYZeroHomeo

theorem domain_open (k : Kind) : IsOpen (domain k) := by
  cases k
  exact finiteAffineOpen
  exact finiteYOpen
  exact infinityAffineOpen
  exact infinityYOpen

theorem full_cover (m : Model) : ∃ k, m∈domain k := by
  have h : m∈(finiteAffineDomain ∪ finiteYDomain) ∪ (infinityAffineDomain ∪ infinityYDomain) := by
    rw [full_four_chart_cover]; trivial
  rcases h with (h|h)|(h|h)
  exact ⟨.W,h⟩
  exact ⟨.Y,h⟩
  exact ⟨.IW,h⟩
  exact ⟨.IY,h⟩

theorem WY_inverse (q : E) (hq : q.2.2≠0) : yToW (wToY q)=q := by
  rcases q with ⟨t,x,y⟩
  simp [wToY,yToW,div_inv_eq_mul,hq]

def HasSmoothTransition (i j : Kind) : Prop :=
  ∃ (U : Set E) (R : E→E), ContDiffOn ℂ ∞ R U ∧
    ∀ (m : Model) (hi : m∈domain i) (hj : m∈domain j),
      (coord i ⟨m,hi⟩).val∈U ∧ R (coord i ⟨m,hi⟩).val=(coord j ⟨m,hj⟩).val

theorem transition_WY : HasSmoothTransition .W .Y :=
  ⟨lastNonzero,wToY,(contDiff_wToY.of_le (by simp)),fun m hw hy=>⟨W_last_ne m hw hy,(actual_quotient_W_Y m hw hy).symm⟩⟩
theorem transition_YW : HasSmoothTransition .Y .W := by
  refine ⟨lastNonzero,yToW,(contDiff_yToW.of_le (by simp)),fun m hy hw=>⟨Y_last_ne m hw hy,?_⟩⟩
  change yToW (actualYZeroHomeo ⟨m,hy⟩).val=_
  rw [actual_quotient_W_Y m hw hy,WY_inverse _ (W_last_ne m hw hy)]
  rfl

theorem transition_WIW : HasSmoothTransition .W .IW :=
  ⟨tNonzero,crossW,(contDiff_crossW.of_le (by simp)),fun m hw hi=>⟨W_time_ne m hw hi,(actual_quotient_W_infinity m hw hi).symm⟩⟩
theorem transition_YIY : HasSmoothTransition .Y .IY :=
  ⟨tNonzero,crossY,(contDiff_crossY.of_le (by simp)),fun m hy hi=>⟨Y_time_ne m hy hi,(actual_quotient_Y_infinity m hy hi).symm⟩⟩
theorem transition_IWW : HasSmoothTransition .IW .W := by
  refine ⟨tNonzero,crossWInv,(contDiff_crossWInv.of_le (by simp)),fun m hi hw=>?_⟩
  have ht := W_time_ne m hw hi
  change (actualInfinityWZeroHomeo ⟨m,hi⟩).val∈tNonzero ∧ crossWInv (actualInfinityWZeroHomeo ⟨m,hi⟩).val=_
  rw [actual_quotient_W_infinity m hw hi]
  exact ⟨inv_ne_zero ht,crossW_inverse _ ht⟩
theorem transition_IYY : HasSmoothTransition .IY .Y := by
  refine ⟨tNonzero,crossYInv,(contDiff_crossYInv.of_le (by simp)),fun m hi hy=>?_⟩
  have ht := Y_time_ne m hy hi
  change (actualInfinityYZeroHomeo ⟨m,hi⟩).val∈tNonzero ∧ crossYInv (actualInfinityYZeroHomeo ⟨m,hi⟩).val=_
  rw [actual_quotient_Y_infinity m hy hi]
  exact ⟨inv_ne_zero ht,crossY_inverse _ ht⟩
theorem transition_IWIY : HasSmoothTransition .IW .IY :=
  ⟨lastNonzero,wToY,(contDiff_wToY.of_le (by simp)),fun m hw hy=>⟨W_last_ne (swapHomeo m) hw hy,(actual_quotient_infinity_W_Y m hw hy).symm⟩⟩
theorem transition_IYIW : HasSmoothTransition .IY .IW := by
  refine ⟨lastNonzero,yToW,(contDiff_yToW.of_le (by simp)),fun m hy hw=>⟨Y_last_ne (swapHomeo m) hw hy,?_⟩⟩
  change yToW (actualInfinityYZeroHomeo ⟨m,hy⟩).val=_
  rw [actual_quotient_infinity_W_Y m hw hy]
  exact WY_inverse _ (W_last_ne (swapHomeo m) hw hy)

theorem transition_trans {i j k : Kind} (hij : HasSmoothTransition i j)
    (hjk : HasSmoothTransition j k) (hmid : ∀ m, m∈domain i→m∈domain k→m∈domain j) :
    HasSmoothTransition i k := by
  obtain ⟨U,R,hR,hij⟩ := hij
  obtain ⟨V,S,hS,hjk⟩ := hjk
  refine ⟨U∩R ⁻¹' V,S∘R,hS.comp (hR.mono inter_subset_left) (fun x hx=>hx.2),?_⟩
  intro m hi hk
  have hj := hmid m hi hk
  obtain ⟨h1,h2⟩ := hij m hi hj
  obtain ⟨h3,h4⟩ := hjk m hj hk
  refine ⟨⟨h1,?_⟩,?_⟩
  · change R (coord i ⟨m,hi⟩).val∈V
    rw [h2]; exact h3
  · change S (R (coord i ⟨m,hi⟩).val)=_
    rw [h2,h4]

theorem transition_refl (i : Kind) : HasSmoothTransition i i :=
  ⟨univ,id,contDiff_id.contDiffOn,fun _ _ _=>⟨trivial,rfl⟩⟩

theorem all_actual_transitions (i j : Kind) : HasSmoothTransition i j := by
  cases i <;> cases j
  · exact transition_refl _
  · exact transition_WY
  · exact transition_WIW
  · exact transition_trans transition_WIW transition_IWIY (fun m hw hy=>(cross_diag_W m hw hy).2)
  · exact transition_YW
  · exact transition_refl _
  · exact transition_trans transition_YIY transition_IYIW (fun m hy hw=>(cross_diag_Y m hy hw).2)
  · exact transition_YIY
  · exact transition_IWW
  · exact transition_trans transition_IWW transition_WY (fun m hw hy=>(cross_diag_Y m hy hw).1)
  · exact transition_refl _
  · exact transition_IWIY
  · exact transition_trans transition_IYY transition_YW (fun m hy hw=>(cross_diag_W m hw hy).1)
  · exact transition_IYY
  · exact transition_IYIW
  · exact transition_refl _

#print axioms all_actual_transitions
end ThomasYauAtlas
