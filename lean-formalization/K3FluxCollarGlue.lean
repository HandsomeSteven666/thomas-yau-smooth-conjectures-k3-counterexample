import K3CutoffFluxExact
import K3ActualCapGlue
open scoped Topology ContDiff
open Set Filter Topology Metric
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauInner ThomasYauCuspChart ThomasYauGlue
noncomputable section
namespace ThomasYauPrimitive

theorem cutoffFluxPotential_inner_collar (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b) (w : ℂ) (hw : Complex.normSq w<a) :
    cutoffFluxPotential c s R a b hc hs G =ᶠ[𝓝 w]
      fun v=>annulusFluxAt c s hc hs G v-annulusFluxAt c s hc hs G (R:ℂ) := by
  filter_upwards [radialChi_inner a b hab w hw] with v hv
  simp [cutoffFluxPotential,hv]

theorem cutoffFluxPotential_outer_collar (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b) (w : ℂ) (hw : b<Complex.normSq w) :
    cutoffFluxPotential c s R a b hc hs G =ᶠ[𝓝 w] fun _=>0 := by
  filter_upwards [radialChi_outer a b hab w hw] with v hv
  simp [cutoffFluxPotential,hv]

theorem cutoffFluxDerivative_inner_collar (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hab : a<b) (w : ℂ) (hw : w∈annulusGood c s)
    (hi : Complex.normSq w<a) :
    fderiv ℝ (cutoffFluxPotential c s R a b hc hs G) w =
      fderiv ℝ (annulusFluxAt c s hc hs G) w := by
  have hf := annulusFluxAt_spatial_deriv c s hc hs hG w hw
  have h := (hf.sub_const (annulusFluxAt c s hc hs G (R:ℂ))).congr_of_eventuallyEq
    (cutoffFluxPotential_inner_collar c s R a b hc hs G hab w hi)
  rw [h.fderiv,hf.fderiv]

theorem cutoffFluxDerivative_outer_collar (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b) (w : ℂ) (hw : b<Complex.normSq w) :
    fderiv ℝ (cutoffFluxPotential c s R a b hc hs G) w=0 := by
  exact ((hasFDerivAt_const (0:ℝ) w).congr_of_eventuallyEq
    (cutoffFluxPotential_outer_collar c s R a b hc hs G hab w hw)).fderiv

theorem scaleFluxPotential_cont {c : ℝ} (s : ℝ) {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    Continuous (scaleFluxPotential s G) := by
  have hx : Continuous (fun p : Curve c=>p.val.1) := continuous_fst.comp continuous_subtype_val
  have hy : Continuous (fun p : Curve c=>p.val.2) := continuous_snd.comp continuous_subtype_val
  exact continuous_const.mul ((continuous_const.mul (Complex.continuous_re.comp (hx.mul hy))).sub (continuous_const.mul hG.1))

end ThomasYauPrimitive

namespace ThomasYauCuspChart


def innerAsScaled (c s R : ℝ) (p : innerPiece c s R) : Scaled c s :=
  ⟨p.val,p.property.2⟩

theorem innerAsScaled_cont (c s R : ℝ) : Continuous (innerAsScaled c s R) :=
  continuous_subtype_val.subtype_mk _

def actualBaseChi (a b : ℝ) (x : ℂ) : ℝ := Real.smoothTransition ((b-‖x‖)/(b-a))

theorem actualBaseChi_square (a b : ℝ) (w : ℂ) : actualBaseChi a b (w^2)=radialChi a b w := by
  rw [actualBaseChi,radialChi,normSq_square_norm]

theorem actualBaseChi_inner (a b : ℝ) (hab : a<b) (x : ℂ) (hx : ‖x‖<a) :
    actualBaseChi a b x=1 := by
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  linarith

theorem actualBaseChi_outer (a b : ℝ) (hab : a<b) (x : ℂ) (hx : b<‖x‖) :
    actualBaseChi a b x=0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hab.le)

-- Common primitive on the original inner piece, to be transported by the
-- exact replacement homeomorphism. It agrees with both parameterizations.
def innerGluedFlux (c s R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) (p : innerPiece c s R) : ℝ :=
  actualBaseChi a b p.val.1*(scaleFluxPotential s G (unscaleActual c s hs (innerAsScaled c s R p))-
    annulusFluxAt c s hc hs G (R:ℂ))

theorem innerGluedFlux_cont (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    Continuous (innerGluedFlux c s R a b hc hs G) := by
  have hC : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hχ : Continuous (actualBaseChi a b) := hC.continuous.comp
    ((continuous_const.sub continuous_norm).div_const _)
  have hΦ := (scaleFluxPotential_cont s hG).comp ((continuous_unscaleActual c s hs).comp (innerAsScaled_cont c s R))
  exact (hχ.comp (continuous_fst.comp continuous_subtype_val)).mul (hΦ.sub continuous_const)

theorem innerGluedFlux_inner (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b) (p : innerPiece c s R) (hp : ‖p.val.1‖<a) :
    innerGluedFlux c s R a b hc hs G p =
      scaleFluxPotential s G (unscaleActual c s hs (innerAsScaled c s R p))-annulusFluxAt c s hc hs G (R:ℂ) := by
  rw [innerGluedFlux,actualBaseChi_inner a b hab _ hp,one_mul]

theorem innerGluedFlux_on_graph (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (w : ℂ) (hw : w≠0) (hp : scaledGraph c s w∈innerPiece c s R) :
    innerGluedFlux c s R a b hc hs G ⟨scaledGraph c s w,hp⟩ =
      cutoffFluxPotential c s R a b hc hs G w := by
  unfold innerGluedFlux cutoffFluxPotential
  change actualBaseChi a b (w^2)*(scaleFluxPotential s G
    (unscaleActual c s hs (innerAsScaled c s R ⟨scaledGraph c s w,hp⟩))-
    annulusFluxAt c s hc hs G (R:ℂ))=_
  rw [actualBaseChi_square]
  have he : innerAsScaled c s R ⟨scaledGraph c s w,hp⟩=annulusLift c s hc w := by
    unfold annulusLift
    rw [dif_pos hw]
    rfl
  rw [he]
  rfl

theorem innerGluedFlux_boundary (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hr : 0<r) (hrR : r<R) (hab : a<b) (hbR : b<R^2)
    (hsub : fixedAnnulus r R⊆annulusGood c s) (w : Metric.sphere (0:ℂ) R) :
    innerGluedFlux c s R a b hc hs G (innerBoundaryParam c s r R hr hrR hsub w)=0 := by
  have hn := w.property
  rw [Metric.mem_sphere,dist_zero_right] at hn
  have hx : ‖(innerBoundaryParam c s r R hr hrR hsub w).val.1‖=R^2 := by
    change ‖w.val^2‖=R^2
    rw [norm_pow,hn]
  rw [innerGluedFlux,actualBaseChi_outer a b hab _ (hx ▸ hbR),zero_mul]

def fluxQuotient (q : ℂ→ℂ) (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hr : 0<r) (hrR : r<R) (hab : a<b) (hbR : b<R^2)
    (hsub : fixedAnnulus r R⊆annulusGood c s) :
    Quot (glueRel (innerBoundaryParam c s r R hr hrR hsub) (capBoundaryParam q R))→ℝ :=
  Quot.lift (Sum.elim (innerGluedFlux c s R a b hc hs G) (fun _ => 0)) (by
    intro p p' h
    cases p <;> cases p'
    · exact congrArg (innerGluedFlux c s R a b hc hs G) h
    · obtain ⟨w,hw,_⟩ := h
      rw [←hw]
      exact innerGluedFlux_boundary c s r R a b hc hs G hr hrR hab hbR hsub w
    · obtain ⟨w,hw,_⟩ := h
      rw [←hw]
      exact (innerGluedFlux_boundary c s r R a b hc hs G hr hrR hab hbR hsub w).symm
    · rfl)

theorem fluxQuotient_cont (q : ℂ→ℂ) (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hab : a<b) (hbR : b<R^2)
    (hsub : fixedAnnulus r R⊆annulusGood c s) :
    Continuous (fluxQuotient q c s r R a b hc hs G hr hrR hab hbR hsub) :=
  continuous_quot_lift _ ((innerGluedFlux_cont c s R a b hc hs hG).sumElim continuous_const)

#print axioms cutoffFluxDerivative_inner_collar
#print axioms cutoffFluxDerivative_outer_collar
#print axioms innerGluedFlux_on_graph
#print axioms fluxQuotient_cont
end ThomasYauCuspChart
