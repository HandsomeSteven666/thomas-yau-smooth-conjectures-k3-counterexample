import K3AmbientSmoothChartCover
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def nonzeroTimeDomain : Set (ℝ × P) := {p | p.1≠0}
def jointAmbientUnscale (p : ℝ × P) : P := ambientUnscaleLinear p.1 p.2

theorem nonzeroTimeDomain_open : IsOpen nonzeroTimeDomain := isOpen_ne.preimage continuous_fst

theorem jointAmbientUnscale_smooth : ContDiffOn ℝ ∞ jointAmbientUnscale nonzeroTimeDomain := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × P => (p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hinv₂ : ContDiffOn ℝ ∞ (fun p : ℝ × P=>((p.1:ℂ)^2)⁻¹) nonzeroTimeDomain :=
    (hs.pow 2).contDiffOn.inv (fun p hp=>pow_ne_zero 2 (by exact_mod_cast hp))
  have hinv₃ : ContDiffOn ℝ ∞ (fun p : ℝ × P=>((p.1:ℂ)^3)⁻¹) nonzeroTimeDomain :=
    (hs.pow 3).contDiffOn.inv (fun p hp=>pow_ne_zero 3 (by exact_mod_cast hp))
  have hX : ContDiff ℝ ∞ (fun p : ℝ × P=>p.2.1) := contDiff_fst.comp contDiff_snd
  have hY : ContDiff ℝ ∞ (fun p : ℝ × P=>p.2.2) := contDiff_snd.comp contDiff_snd
  exact (hinv₂.mul hX.contDiffOn).prodMk (hinv₃.mul hY.contDiffOn)

def jointHamDomain {c : ℝ} (C : PrimitiveChart c) (W : Set P) : Set (ℝ × P) :=
  {p | p.1≠0 ∧ jointAmbientUnscale p∈W ∧ C.coord (jointAmbientUnscale p)∈C.target}

theorem jointHamDomain_open {c : ℝ} (C : PrimitiveChart c) (W : Set P)
    (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W) : IsOpen (jointHamDomain C W) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hns : p∈nonzeroTimeDomain := hp.1
  have hU := (jointAmbientUnscale_smooth.continuousOn p hns).continuousAt (nonzeroTimeDomain_open.mem_nhds hns)
  have hQ := (hC.continuousOn.continuousAt (hW.mem_nhds hp.2.1)).comp hU
  filter_upwards [nonzeroTimeDomain_open.mem_nhds hns,hU.tendsto (hW.mem_nhds hp.2.1),
    hQ.tendsto (C.target_open.mem_nhds hp.2.2)] with q hq hqu hqq
  exact ⟨hq,hqu,hqq⟩

theorem jointHamDomain_contains {c : ℝ} (C : PrimitiveChart c) (W : Set P) (s : ℝ) (hs : s≠0)
    (z : C.target) (hz : (C.X z,C.Y z)∈W) :
    (s,innerJointGraph C (s,z.val))∈jointHamDomain C W := by
  change s≠0 ∧ ambientUnscaleLinear s (innerJointGraph C (s,z.val))∈W ∧
    C.coord (ambientUnscaleLinear s (innerJointGraph C (s,z.val)))∈C.target
  rw [ambientUnscaleLinear_graph s hs C z,actual_chart_coord_graph]
  exact ⟨hs,hz,z.property⟩

def jointInnerHamiltonian {c : ℝ} (G : Curve c→ℝ) (C : PrimitiveChart c) (p : ℝ × P) : ℝ :=
  innerHamiltonianExt p.1 G C p.2

theorem jointInnerHamiltonian_smooth {c : ℝ} {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (W : Set P) (_hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W) :
    ContDiffOn ℝ ∞ (jointInnerHamiltonian G C) (jointHamDomain C W) := by
  have hU : ContDiffOn ℝ ∞ jointAmbientUnscale (jointHamDomain C W) := jointAmbientUnscale_smooth.mono (show jointHamDomain C W⊆nonzeroTimeDomain from fun _ hp=>hp.1)
  have hcoord : ContDiffOn ℝ ∞ (fun p : ℝ × P=>C.coord (jointAmbientUnscale p)) (jointHamDomain C W) :=
    hC.comp hU (fun _ hp=>hp.2.1)
  exact ((innerJointFlux_smooth hG C).comp (contDiff_fst.contDiffOn.prodMk hcoord) (fun _ hp=>⟨mem_univ _,hp.2.2⟩)).neg

def jointInnerHamiltonianField {c : ℝ} (G : Curve c→ℝ) (C : PrimitiveChart c) (p : ℝ × P) : P :=
  darbouxHamiltonianVector ((fderiv ℝ (jointInnerHamiltonian G C) p).comp (ContinuousLinearMap.inr ℝ ℝ P))

theorem jointInnerHamiltonianField_smooth {c : ℝ} {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (W : Set P) (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W) :
    ContDiffOn ℝ ∞ (jointInnerHamiltonianField G C) (jointHamDomain C W) := by
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen (jointHamDomain_open C W hW hC)).mp
    (jointInnerHamiltonian_smooth hG C W hW hC)
  have hEval (v : ℝ × P) : ContDiffOn ℝ ∞ (fun p => fderiv ℝ (jointInnerHamiltonian G C) p v) (jointHamDomain C W) :=
    hD.2.clm_apply contDiffOn_const
  have hRe (v : ℝ × P) : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ (jointInnerHamiltonian G C) p v:ℂ)) (jointHamDomain C W) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hEval v)
  have hI : ContDiffOn ℝ ∞ (fun _ : ℝ × P=>Complex.I) (jointHamDomain C W) := contDiffOn_const
  have hy := ((hRe (0,(0,1))).sub ((hRe (0,(0,Complex.I))).mul hI)).neg
  have hx := (hRe (0,(1,0))).sub ((hRe (0,(Complex.I,0))).mul hI)
  exact hy.prodMk hx

theorem jointInnerHamiltonian_spatial_fderiv {c : ℝ} {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (W : Set P) (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W)
    (s : ℝ) (p : P) (hp : (s,p)∈jointHamDomain C W) :
    (fderiv ℝ (jointInnerHamiltonian G C) (s,p)).comp (ContinuousLinearMap.inr ℝ ℝ P)=
      fderiv ℝ (innerHamiltonianExt s G C) p := by
  have hsm := jointInnerHamiltonian_smooth hG C W hW hC
  have hD := ((hsm (s,p) hp).contDiffAt ((jointHamDomain_open C W hW hC).mem_nhds hp)).differentiableAt (by simp)
  have hinc : HasFDerivAt (fun q : P=>(s,q)) (ContinuousLinearMap.inr ℝ ℝ P) p := by
    exact (hasFDerivAt_const s p).prodMk (hasFDerivAt_id p)
  exact (hD.hasFDerivAt.comp p hinc).fderiv.symm

theorem jointInnerHamiltonianField_normal {c : ℝ} {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (W : Set P) (hW : IsOpen W) (hC : ContDiffOn ℝ ∞ C.coord W)
    (s : ℝ) (hs : s≠0) (z : C.target) (hz : (C.X z,C.Y z)∈W) :
    ∃ t : ℂ, jointInnerHamiltonianField G C (s,innerJointGraph C (s,z.val))-
        scaleChartVelocity s C z=scaleChartTangent s C z t := by
  unfold jointInnerHamiltonianField
  rw [jointInnerHamiltonian_spatial_fderiv hG C W hW hC _ _ (jointHamDomain_contains C W s hs z hz)]
  exact (actual_inner_local_Hamiltonian_normal s hs hG C z).2

theorem actual_inner_joint_smooth_hamiltonian_cover (c : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (p : Curve c) :
    ∃ (C : PrimitiveChart c) (z : C.target) (W : Set P),
      (C.chart.symm z).val=p ∧ IsOpen (jointHamDomain C W) ∧
      ContDiffOn ℝ ∞ (jointInnerHamiltonian G C) (jointHamDomain C W) ∧
      ContDiffOn ℝ ∞ (jointInnerHamiltonianField G C) (jointHamDomain C W) ∧
      (∀ s : ℝ, s≠0 → (s,innerJointGraph C (s,z.val))∈jointHamDomain C W ∧
        ∃ t : ℂ, jointInnerHamiltonianField G C (s,innerJointGraph C (s,z.val))-
          scaleChartVelocity s C z=scaleChartTangent s C z t) := by
  obtain ⟨C,hp,W,hW,hm,hC⟩ := actual_chart_ambient_smooth_cover c hc p
  let z := C.chart ⟨p,hp⟩
  have hz : (C.chart.symm z).val=p := congrArg Subtype.val (C.chart.symm_apply_apply ⟨p,hp⟩)
  have hzw : (C.X z,C.Y z)∈W := by
    rw [←C.coordinates z,hz]
    exact hm
  refine ⟨C,z,W,hz,jointHamDomain_open C W hW hC,jointInnerHamiltonian_smooth hG C W hW hC,
    jointInnerHamiltonianField_smooth hG C W hW hC,?_⟩
  intro s hs
  exact ⟨jointHamDomain_contains C W s hs z hzw,jointInnerHamiltonianField_normal hG C W hW hC s hs z hzw⟩

#print axioms actual_inner_joint_smooth_hamiltonian_cover
#print axioms jointInnerHamiltonian_smooth
#print axioms jointInnerHamiltonianField_smooth
#print axioms jointInnerHamiltonianField_normal
end ThomasYauPrimitive
