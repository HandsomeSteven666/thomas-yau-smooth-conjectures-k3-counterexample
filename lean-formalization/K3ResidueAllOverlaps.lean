import K3ResidueTransitionAtlas
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCompact ThomasYauTransitions ThomasYauModelLocal
namespace ThomasYauResidueTransition

def residue_YW (k : ℂ) : ResidueTransition k .Y .W :=
  residue_inverse (residue_WY k) lastNonzero yToW open_last (contDiff_yToW.of_le (by simp))
    (fun p hp=>WY_inverse p hp) (fun m hy hw=>by
      refine ⟨Y_last_ne m hw hy,?_⟩
      change yToW (actualYZeroHomeo ⟨m,hy⟩).val=_
      rw [actual_quotient_W_Y m hw hy,WY_inverse _ (W_last_ne m hw hy)]
      rfl)

def residue_IYIW (k : ℂ) : ResidueTransition k .IY .IW :=
  residue_inverse (residue_IWIY k) lastNonzero yToW open_last (contDiff_yToW.of_le (by simp))
    (fun p hp=>WY_inverse p hp) (fun m hy hw=>by
      refine ⟨Y_last_ne (swapHomeo m) hw hy,?_⟩
      change yToW (actualInfinityYZeroHomeo ⟨m,hy⟩).val=_
      rw [actual_quotient_infinity_W_Y m hw hy]
      exact WY_inverse _ (W_last_ne (swapHomeo m) hw hy))

def residue_IWW (k : ℂ) : ResidueTransition k .IW .W :=
  residue_inverse (residue_WIW k) tNonzero crossWInv open_time (contDiff_crossWInv.of_le (by simp))
    (fun p hp=>crossW_inverse p hp) (fun m hi hw=>by
      have ht := W_time_ne m hw hi
      change (actualInfinityWZeroHomeo ⟨m,hi⟩).val∈tNonzero ∧ crossWInv (actualInfinityWZeroHomeo ⟨m,hi⟩).val=_
      rw [actual_quotient_W_infinity m hw hi]
      exact ⟨inv_ne_zero ht,crossW_inverse _ ht⟩)

def residue_IYY (k : ℂ) : ResidueTransition k .IY .Y :=
  residue_inverse (residue_YIY k) tNonzero crossYInv open_time (contDiff_crossYInv.of_le (by simp))
    (fun p hp=>crossY_inverse p hp) (fun m hi hy=>by
      have ht := Y_time_ne m hy hi
      change (actualInfinityYZeroHomeo ⟨m,hi⟩).val∈tNonzero ∧ crossYInv (actualInfinityYZeroHomeo ⟨m,hi⟩).val=_
      rw [actual_quotient_Y_infinity m hy hi]
      exact ⟨inv_ne_zero ht,crossY_inverse _ ht⟩)

theorem transition_comp_deriv {k : ℂ} {i j l : Kind} (F : ResidueTransition k i j)
    (G : ResidueTransition k j l) (m : Model) (hi : m∈domain i) (hj : m∈domain j) (hl : m∈domain l) (v : E) :
    fderiv ℂ (G.R∘F.R) (coord i ⟨m,hi⟩).val v=
      fderiv ℂ G.R (coord j ⟨m,hj⟩).val (fderiv ℂ F.R (coord i ⟨m,hi⟩).val v) := by
  obtain ⟨h1,h2⟩ := F.coords m hi hj
  obtain ⟨h3,_⟩ := G.coords m hj hl
  have hdF := (F.smoothR.contDiffAt (F.openU.mem_nhds h1)).differentiableAt (by simp)
  have hdG := (G.smoothR.contDiffAt (G.openU.mem_nhds (h2.symm ▸ h3))).differentiableAt (by simp)
  have h := (hdG.hasFDerivAt.comp _ hdF.hasFDerivAt).fderiv
  rw [h,h2]
  rfl

def residue_trans {k : ℂ} {i j l : Kind} (F : ResidueTransition k i j) (G : ResidueTransition k j l)
    (hmid : ∀ m, m∈domain i→m∈domain l→m∈domain j) : ResidueTransition k i l where
  U := F.U∩F.R ⁻¹' G.U
  R := G.R∘F.R
  openU := F.smoothR.continuousOn.isOpen_inter_preimage F.openU G.openU
  smoothR := G.smoothR.comp (F.smoothR.mono inter_subset_left) (fun _ h=>h.2)
  coords m hi hl := by
    have hj := hmid m hi hl
    obtain ⟨h1,h2⟩ := F.coords m hi hj
    obtain ⟨h3,h4⟩ := G.coords m hj hl
    refine ⟨⟨h1,?_⟩,?_⟩
    · change F.R _∈G.U
      rwa [h2]
    · change G.R (F.R _)=_
      rw [h2,h4]
  tangent m hi hl v := by
    have hj := hmid m hi hl
    rw [transition_comp_deriv F G m hi hj hl v,G.tangent m hj hl,F.tangent m hi hj]
  res m hi hl v w hv hw := by
    have hj := hmid m hi hl
    rw [transition_comp_deriv F G m hi hj hl v,transition_comp_deriv F G m hi hj hl w,
      G.res m hj hl _ _ ((F.tangent m hi hj v).mpr hv) ((F.tangent m hi hj w).mpr hw),F.res m hi hj v w hv hw]

def all_residue_transitions (k : ℂ) (i j : Kind) : ResidueTransition k i j := by
  cases i <;> cases j
  · exact residue_refl k _
  · exact residue_WY k
  · exact residue_WIW k
  · exact residue_trans (residue_WIW k) (residue_IWIY k) (fun m hw hy=>(cross_diag_W m hw hy).2)
  · exact residue_YW k
  · exact residue_refl k _
  · exact residue_trans (residue_YIY k) (residue_IYIW k) (fun m hy hw=>(cross_diag_Y m hy hw).2)
  · exact residue_YIY k
  · exact residue_IWW k
  · exact residue_trans (residue_IWW k) (residue_WY k) (fun m hw hy=>(cross_diag_Y m hy hw).1)
  · exact residue_refl k _
  · exact residue_IWIY k
  · exact residue_trans (residue_IYY k) (residue_YW k) (fun m hy hw=>(cross_diag_W m hw hy).1)
  · exact residue_IYY k
  · exact residue_IYIW k
  · exact residue_refl k _

theorem all_packet_residue_compatible (k : ℂ) (p q : Packet) (z u v : H)
    (hz : z∈(p.chart.symm ≫ₕ q.chart).source) :
    packetOmega k q ((p.chart.symm ≫ₕ q.chart) z)
      (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z u) (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z v)=
        packetOmega k p z u v :=
  let F := all_residue_transitions k p.kind q.kind
  packet_overlap_from_ambient k p q F.U F.R F.openU F.smoothR F.coords F.res z u v hz

#print axioms all_residue_transitions
#print axioms all_packet_residue_compatible
end ThomasYauResidueTransition
