import K3AnnulusJointSmooth
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths
noncomputable section
namespace ThomasYauPrimitive

theorem annulusJointDomain_open (c R : ℝ) : IsOpen (annulusJointDomain c R) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hn : (p.1:ℂ)≠0 := by exact_mod_cast hp.1
  have hs : ContinuousAt (fun p : ℝ × ℂ=>(p.1:ℂ)) p :=
    (Complex.continuous_ofReal.comp continuous_fst).continuousAt
  have hw : ContinuousAt (fun p : ℝ × ℂ=>p.2/(p.1:ℂ)) p := continuous_snd.continuousAt.div hs hn
  have hR : ContinuousAt (fun p : ℝ × ℂ=>(R:ℂ)/(p.1:ℂ)) p := continuousAt_const.div hs hn
  have hg := hw.tendsto ((annulusGood_open c 1).mem_nhds (annulusGood_rescale c p.1 hp.1 p.2 hp.2.1))
  have hrg := hR.tendsto ((annulusGood_open c 1).mem_nhds (annulusGood_rescale c p.1 hp.1 (R:ℂ) hp.2.2))
  have hsn : ∀ᶠ q : ℝ × ℂ in 𝓝 p, q.1≠0 :=
    continuous_fst.continuousAt.tendsto (isOpen_ne.mem_nhds hp.1)
  filter_upwards [hsn,hg,hrg] with q hq hqg hqrg
  change q.2/(q.1:ℂ)∈annulusGood c 1 at hqg
  change (R:ℂ)/(q.1:ℂ)∈annulusGood c 1 at hqrg
  change q.1≠0 ∧ q.2∈annulusGood c q.1 ∧ (R:ℂ)∈annulusGood c q.1
  have hw0 : q.2≠0 := by
    intro h
    exact hqg.1 (by rw [h,zero_div])
  have hR0 : (R:ℂ)≠0 := by
    intro h
    exact hqrg.1 (by rw [h,zero_div])
  refine ⟨hq,⟨hw0,?_⟩,⟨hR0,?_⟩⟩
  · rw [←annulusRatio_rescale c q.1 hq q.2 hw0]
    exact hqg.2
  · rw [←annulusRatio_rescale c q.1 hq (R:ℂ) hR0]
    exact hqrg.2

def jointAnnulusPotential (c R : ℝ) (hc : 0<c) (G : Curve c→ℝ) (p : ℝ × ℂ) : ℝ :=
  normalizedAnnulusTime c hc G (R:ℂ) p.2 p.1

def jointFlux (c R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ) (p : ℝ × ℂ) : ℝ :=
  if ht : p.1≠0 then cutoffFluxPotential c p.1 R a b hc ht G p.2 else 0

theorem jointAnnulusPotential_time_deriv (c R : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (p : ℝ × ℂ) (hp : p∈annulusJointDomain c R) :
    fderiv ℝ (jointAnnulusPotential c R hc G) p (1,0)=
      -annulusFluxAt c p.1 hc hp.1 G p.2+annulusFluxAt c p.1 hc hp.1 G (R:ℂ) := by
  have hsm : ContDiffOn ℝ ∞ (jointAnnulusPotential c R hc G) (annulusJointDomain c R) :=
    normalizedAnnulusTime_joint_smooth c R hc hG
  have hD := ((hsm p hp).contDiffAt ((annulusJointDomain_open c R).mem_nhds hp)).differentiableAt (by simp)
  have hpath : HasDerivAt (fun t : ℝ=>(t,p.2)) (1,0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  have h := hD.hasFDerivAt.comp_hasDerivAt p.1 hpath
  exact h.unique (normalizedAnnulusTime_deriv c p.1 hc hp.1 hG (R:ℂ) p.2 hp.2.2 hp.2.1)

theorem jointFlux_smooth (c R a b : ℝ) (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (jointFlux c R a b hc G) (annulusJointDomain c R) := by
  have hsm : ContDiffOn ℝ ∞ (jointAnnulusPotential c R hc G) (annulusJointDomain c R) :=
    normalizedAnnulusTime_joint_smooth c R hc hG
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen (annulusJointDomain_open c R)).mp hsm
  have heval : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => fderiv ℝ (jointAnnulusPotential c R hc G) p (1,0)) (annulusJointDomain c R) :=
    hD.2.clm_apply contDiffOn_const
  apply (((radialChi_smooth a b).comp contDiff_snd).contDiffOn.mul heval.neg).congr
  intro p hp
  rw [jointFlux,dif_pos hp.1,cutoffFluxPotential,jointAnnulusPotential_time_deriv c R hc hG p hp]
  simp only [Function.comp_apply]
  ring

#print axioms annulusJointDomain_open
#print axioms jointFlux_smooth
end ThomasYauPrimitive
