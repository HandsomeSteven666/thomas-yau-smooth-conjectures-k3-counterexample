import K3AnnulusFluxSpatial
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def radialChiCoeff (a b : ℝ) (w : ℂ) : ℂ :=
  realFormCoeff (fderiv ℝ (radialChi a b) w)

theorem normalizedCutoff_explicit (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    normalizedCutoff c s r R a b hc hs G w=
      w^3+(radialChi a b w:ℂ)*(annulusY c s w-w^3)+
        (normalizedAnnulus c s hc hs G (R:ℂ) w:ℂ)*radialChiCoeff a b w/(2*w) := by
  unfold normalizedCutoff
  symm
  apply cutoffY_unique _ _ w hw.1
  intro v
  have hχ := ((radialChi_smooth a b).differentiable (by simp) w).hasFDerivAt
  have hf := normalizedAnnulus_deriv c s hc hs hG (R:ℂ) w hw
  rw [(hχ.mul hf).fderiv]
  let f := normalizedAnnulus c s hc hs G (R:ℂ) w
  let χ := radialChi a b w
  let D := fderiv ℝ (radialChi a b) w
  have hN : (2:ℂ)*w≠0 := mul_ne_zero (by norm_num) hw.1
  have he : ((w^3+(χ:ℂ)*(annulusY c s w-w^3)+(f:ℂ)*realFormCoeff D/(2*w)-w^3)*(2*w)*v) =
      (χ:ℂ)*((annulusY c s w-w^3)*(2*w)*v)+(f:ℂ)*(realFormCoeff D*v) := by
    field_simp [hN,hw.1]; ring
  change ((w^3+(χ:ℂ)*(annulusY c s w-w^3)+(f:ℂ)*realFormCoeff D/(2*w)-w^3)*(2*w)*v).re =
    χ*(((annulusY c s w-w^3)*(2*w))*v).re+f*D v
  rw [he,Complex.add_re,Complex.mul_re (χ:ℂ),Complex.mul_re (f:ℂ)]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realFormCoeff_apply]

def cutoffTimeY (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ) (w : ℂ) (t : ℝ) : ℂ :=
  if ht : t≠0 then normalizedCutoff c t r R a b hc ht G w else w^3

def cutoffFluxPotential (c s R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) (w : ℂ) : ℝ :=
  radialChi a b w*(annulusFluxAt c s hc hs G w-annulusFluxAt c s hc hs G (R:ℂ))

def cutoffTimeD (c s R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) (w : ℂ) : ℂ :=
  (radialChi a b w:ℂ)*annulusYtimeD c s w+
  ((-annulusFluxAt c s hc hs G w+annulusFluxAt c s hc hs G (R:ℂ):ℝ):ℂ)*radialChiCoeff a b w/(2*w)

theorem annulusGood_time_eventually (c s : ℝ) (w : ℂ) (hw : w∈annulusGood c s) :
    ∀ᶠ t in 𝓝 s, w∈annulusGood c t := by
  have hcon : Continuous (fun t : ℝ => (annulusRatio c t w).re) := by
    unfold annulusRatio
    fun_prop
  have hO : IsOpen {t : ℝ | 0<(annulusRatio c t w).re} := isOpen_lt continuous_const hcon
  filter_upwards [hO.mem_nhds hw.2] with t ht
  exact ⟨hw.1,ht⟩

theorem cutoffTimeY_eq_eventually (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    cutoffTimeY c r R a b hc G w =ᶠ[𝓝 s]
      fun t => w^3+(radialChi a b w:ℂ)*(annulusY c t w-w^3)+
        (normalizedAnnulusTime c hc G (R:ℂ) w t:ℂ)*radialChiCoeff a b w/(2*w) := by
  filter_upwards [isOpen_ne.mem_nhds hs,annulusGood_time_eventually c s w hw] with t ht htw
  rw [cutoffTimeY,dif_pos ht,normalizedCutoff_explicit c t r R a b hc ht hG w htw]
  unfold normalizedAnnulusTime annulusTimePrimitive normalizedAnnulus
  rw [dif_pos ht,dif_pos ht]

theorem cutoffTimeY_deriv (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ)
    (hR : (R:ℂ)∈annulusGood c s) (hw : w∈annulusGood c s) :
    HasDerivAt (cutoffTimeY c r R a b hc G w) (cutoffTimeD c s R a b hc hs G w) s := by
  have h := (((annulusY_time_deriv c s hs w hw).sub_const (w^3)).const_mul
    (radialChi a b w:ℂ)).const_add (w^3)
  have h2 := ((normalizedAnnulusTime_deriv c s hc hs hG (R:ℂ) w hR hw).ofReal_comp.mul_const
    (radialChiCoeff a b w)).div_const (2*w)
  exact (h.add h2).congr_of_eventuallyEq (cutoffTimeY_eq_eventually c s r R a b hc hs hG w hw)

theorem cutoffFluxPotential_deriv (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    HasFDerivAt (cutoffFluxPotential c s R a b hc hs G)
      (Complex.reCLM.comp ((-cutoffTimeD c s R a b hc hs G w*(2*w)) • (1:ℂ→L[ℝ]ℂ))) w := by
  have hχ := ((radialChi_smooth a b).differentiable (by simp) w).hasFDerivAt
  have hf := (annulusFluxAt_spatial_deriv c s hc hs hG w hw).sub_const (annulusFluxAt c s hc hs G (R:ℂ))
  have h := hχ.mul hf
  convert h using 1
  ext v
  let χ := radialChi a b w
  let f := annulusFluxAt c s hc hs G w-annulusFluxAt c s hc hs G (R:ℂ)
  let D := fderiv ℝ (radialChi a b) w
  change (-cutoffTimeD c s R a b hc hs G w*(2*w)*v).re =
    χ*((-annulusYtimeD c s w*(2*w))*v).re+f*D v
  have hn : (2:ℂ)*w≠0 := mul_ne_zero (by norm_num) hw.1
  have he : -cutoffTimeD c s R a b hc hs G w*(2*w)*v =
      (χ:ℂ)*((-annulusYtimeD c s w*(2*w))*v)+(f:ℂ)*(realFormCoeff D*v) := by
    unfold cutoffTimeD radialChiCoeff
    dsimp only [χ,f,D]
    push_cast
    field_simp [hn,hw.1]; ring
  rw [he,Complex.add_re,Complex.mul_re (χ:ℂ),Complex.mul_re (f:ℂ)]
  simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,realFormCoeff_apply]

theorem cutoff_actual_flux_exact (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ)
    (hR : (R:ℂ)∈annulusGood c s) (hw : w∈annulusGood c s) (v : ℂ) :
    HasDerivAt (fun t : ℝ=>(w^2,cutoffTimeY c r R a b hc G w t)) (0,cutoffTimeD c s R a b hc hs G w) s ∧
    fderiv ℝ (cutoffFluxPotential c s R a b hc hs G) w v =
      (wedge (0,cutoffTimeD c s R a b hc hs G w)
        (2*w*v,fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w v)).re := by
  refine ⟨(hasDerivAt_const s (w^2)).prodMk (cutoffTimeY_deriv c s r R a b hc hs hG w hR hw),?_⟩
  rw [(cutoffFluxPotential_deriv c s R a b hc hs hG w hw).fderiv]
  change ((-cutoffTimeD c s R a b hc hs G w*(2*w))*v).re = _
  simp only [wedge,Prod.fst,Prod.snd,zero_mul,zero_sub]
  congr 1
  ring

#print axioms cutoffTimeY_deriv
#print axioms cutoffFluxPotential_deriv
#print axioms cutoff_actual_flux_exact
end ThomasYauPrimitive
