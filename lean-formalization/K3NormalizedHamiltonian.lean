import K3SmoothLocalHamiltonian
import K3JointFluxSmooth
import K3AnnulusLocalHamiltonianFlow
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def refTimeDomain (c R : ℝ) : Set ℝ := {s | s≠0 ∧ (R:ℂ)∈annulusGood c s}
theorem refTimeDomain_open (c R : ℝ) : IsOpen (refTimeDomain c R) := by
  have he : refTimeDomain c R = (fun s : ℝ => (s,(R:ℂ))) ⁻¹' annulusJointDomain c R := by
    ext s; simp [refTimeDomain,annulusJointDomain]
  rw [he]
  exact (annulusJointDomain_open c R).preimage (continuous_id.prodMk continuous_const)

def referenceFlux (c R : ℝ) (hc : 0<c) (G : Curve c→ℝ) (s : ℝ) : ℝ :=
  if hs : s≠0 then annulusFluxAt c s hc hs G (R:ℂ) else 0

theorem referenceFlux_smooth (c R : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (referenceFlux c R hc G) (refTimeDomain c R) := by
  have hinc : ContDiff ℝ ∞ (fun s : ℝ => (s,(R:ℂ))) := contDiff_id.prodMk contDiff_const
  have hm : MapsTo (fun s : ℝ => (s,(R:ℂ))) (refTimeDomain c R) (annulusJointDomain c R) :=
    fun _ hp => ⟨hp.1,hp.2,hp.2⟩
  have hr : ContDiffOn ℝ ∞ (fun s : ℝ => (R:ℂ)/(s:ℂ)) (refTimeDomain c R) :=
    (annulusJoint_reference_rescale_smooth c R).comp hinc.contDiffOn hm
  have hY : ContDiffOn ℝ ∞ (fun s : ℝ => annulusY c 1 ((R:ℂ)/(s:ℂ))) (refTimeDomain c R) :=
    (annulusY_smooth c 1).comp hr (fun s hp=>annulusGood_rescale c s hp.1 _ hp.2)
  have hG' := (unscaledG_joint_ref_smooth c R hc hG).comp hinc.contDiffOn hm
  have hXY := Complex.reCLM.contDiff.comp_contDiffOn ((hr.pow 2).mul hY)
  have h2 : ContDiffOn ℝ ∞ (fun _ : ℝ => (2:ℝ)) (refTimeDomain c R) := contDiffOn_const
  have h5 : ContDiffOn ℝ ∞ (fun _ : ℝ => (5:ℝ)) (refTimeDomain c R) := contDiffOn_const
  have h := (contDiff_id.pow 4).contDiffOn.mul ((h2.mul hXY).sub (h5.mul hG'))
  apply h.congr
  intro s hp
  rw [referenceFlux,dif_pos hp.1,annulusFluxAt,annulusUnscaled_rescale c s hc hp.1 _ hp.2.1]
  unfold scaleFluxPotential
  rw [annulusUnscaled_coords c 1 hc one_ne_zero _ (annulusGood_rescale c s hp.1 _ hp.2).1]
  simp [Function.comp_apply]


def normalizedInnerHam {c : ℝ} (R : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (C : PrimitiveChart c) (p : ℝ × P) : ℝ :=
  jointInnerHamiltonian G C p + referenceFlux c R hc G p.1

def normalizedInnerDomain {c : ℝ} (R : ℝ) (C : PrimitiveChart c) (W : Set P) :
    Set (ℝ × P) := jointHamDomain C W ∩ Prod.fst ⁻¹' refTimeDomain c R

theorem normalizedInnerDomain_open {c : ℝ} (R : ℝ) (C : PrimitiveChart c) (W : Set P)
    (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W) :
    IsOpen (normalizedInnerDomain R C W) :=
  (jointHamDomain_open C W hW hC).inter ((refTimeDomain_open c R).preimage continuous_fst)

theorem normalizedInnerHam_smooth {c : ℝ} (R : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (C : PrimitiveChart c) (W : Set P)
    (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W) :
    ContDiffOn ℝ ∞ (normalizedInnerHam R hc G C) (normalizedInnerDomain R C W) :=
  ((jointInnerHamiltonian_smooth hG C W hW hC).mono inter_subset_left).add
    ((referenceFlux_smooth c R hc hG).comp contDiff_fst.contDiffOn (fun _ hp=>hp.2))

theorem normalizedInnerHam_value {c : ℝ} (R : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (C : PrimitiveChart c) (s : ℝ) (hs : s≠0) (z : C.target) :
    normalizedInnerHam R hc G C (s,innerJointGraph C (s,z.val)) =
      -scaleFluxInChart s G C z + annulusFluxAt c s hc hs G (R:ℂ) := by
  unfold normalizedInnerHam jointInnerHamiltonian referenceFlux
  rw [dif_pos hs,innerHamiltonianExt_on_graph s hs G C z]

def jointAnnulusHamDomain (c R : ℝ) (w : ℂ) : Set (ℝ × P) :=
  {p | p.2.1∈localAnnulusRootDomain w ∧ (p.1,localAnnulusRoot w p.2.1)∈annulusJointDomain c R}

def jointAnnulusHam (c R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ) (w : ℂ)
    (p : ℝ × P) : ℝ := -jointFlux c R a b hc G (p.1,localAnnulusRoot w p.2.1)

theorem localAnnulusRoot_smooth (w : ℂ) : ContDiffOn ℝ ∞ (localAnnulusRoot w) (localAnnulusRootDomain w) := by
  have hd : DifferentiableOn ℂ (localAnnulusRoot w) (localAnnulusRootDomain w) := by
    intro x hx
    unfold localAnnulusRoot root
    have hh : (x/w^2)∈Complex.slitPlane := Or.inl hx
    exact ((differentiableAt_const w).mul ((differentiableAt_id.div_const (w^2)).cpow_const hh)).differentiableWithinAt
  exact (hd.contDiffOn (localAnnulusRootDomain_open w)).restrict_scalars ℝ

theorem jointAnnulusHamDomain_open (c R : ℝ) (w : ℂ) :
    IsOpen (jointAnnulusHamDomain c R w) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hW := (localAnnulusRootDomain_open w).mem_nhds hp.1
  have hX : ContinuousAt (fun q : ℝ × P=>q.2.1) p := (continuous_fst.comp continuous_snd).continuousAt
  have hroot : ContinuousAt (fun q : ℝ × P=>localAnnulusRoot w q.2.1) p := by
    have h : ContinuousAt (localAnnulusRoot w) p.2.1 := (localAnnulusRoot_smooth w).continuousOn.continuousAt hW
    exact h.comp' (x := p) hX
  have hmap : ContinuousAt (fun q : ℝ × P=>(q.1,localAnnulusRoot w q.2.1)) p := continuous_fst.continuousAt.prodMk hroot
  filter_upwards [hX.tendsto hW,hmap.tendsto ((annulusJointDomain_open c R).mem_nhds hp.2)] with q hq hqa
  exact ⟨hq,hqa⟩

theorem jointAnnulusHam_smooth (c R a b : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (w : ℂ) :
    ContDiffOn ℝ ∞ (jointAnnulusHam c R a b hc G w) (jointAnnulusHamDomain c R w) := by
  have hx : ContDiff ℝ ∞ (fun q : ℝ × P=>q.2.1) := contDiff_fst.comp contDiff_snd
  have hroot : ContDiffOn ℝ ∞ (fun q : ℝ × P=>localAnnulusRoot w q.2.1) (jointAnnulusHamDomain c R w) :=
    (localAnnulusRoot_smooth w).comp hx.contDiffOn (fun _ hp=>hp.1)
  exact ((jointFlux_smooth c R a b hc hG).comp (contDiff_fst.contDiffOn.prodMk hroot) (fun _ hp=>hp.2)).neg

theorem jointAnnulusHam_value (c R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (s : ℝ) (hs : s≠0) (r : ℝ) (w : ℂ) (hw : w≠0) :
    jointAnnulusHam c R a b hc G w (s,normalizedGraph c s r R a b hc hs G w)=
      -cutoffFluxPotential c s R a b hc hs G w := by
  unfold jointAnnulusHam jointFlux
  rw [dif_pos hs]
  change -cutoffFluxPotential c s R a b hc hs G (localAnnulusRoot w (w^2))=_
  rw [(localAnnulusRoot_center w hw).2]

#print axioms referenceFlux_smooth
#print axioms normalizedInnerHam_smooth
#print axioms normalizedInnerHam_value
#print axioms jointAnnulusHam_smooth
#print axioms jointAnnulusHam_value
end ThomasYauPrimitive
