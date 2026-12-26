import K3ActualCoreVelocity
import K3JointGlobalExtension
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem wideCoreGraph_mem (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hr : 0<r) (hrR : r≤R) (haR : a<R^2) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (s : ℝ) (hs : s∈Icc l u) (hs0 : s≠0)
    (C : PrimitiveChart c) (z : C.target) (hz : ‖(innerJointGraph C (s,z.val)).1‖<a) :
    (s,innerJointGraph C (s,z.val))∈jointReplacement c r R a b l u hc G := by
  let p := innerJointGraph C (s,z.val)
  have hpoly : p.2^2=(p.1+(c:ℂ)*(s:ℂ)^2)*(p.1^2+(s:ℂ)^4) := by
    dsimp [p]
    rw [←core_graph_scaled c s C z]
    exact (scale c s (C.chart.symm z).val).property
  by_cases h : ‖p.1‖≤r^2
  · exact Or.inl ⟨hs,h,hpoly⟩
  · have hg : p∈normalizedGraph c s r R a b hc hs0 G '' fixedAnnulus r R :=
      (inner_collar_eq c s r R a b hc hs0 hG hab hr.le (hr.le.trans hrR) (hsub s hs)
        p.1 p.2 (le_of_not_ge h) (hz.trans haR).le hz).mpr hpoly
    obtain ⟨w,hw,he⟩ := hg
    exact Or.inr ⟨(s,w),⟨hs,hw⟩,(jointNormalizedGraph_value c r R a b hc G s hs0 w).trans (congrArg (fun v : P=>(s,v)) he)⟩

theorem wideCoreGraph_prescription (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a)
    (hab : a<b) (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (s : ℝ) (hs0 : s≠0) (C : PrimitiveChart c) (z : C.target)
    (hz : ‖(innerJointGraph C (s,z.val)).1‖<a)
    (hp : (s,innerJointGraph C (s,z.val))∈jointReplacement c r R a b l u hc G) :
    replacementPrescription c r R a b l u hc G (s,innerJointGraph C (s,z.val))=
      -scaleFluxInChart s G C z+annulusFluxAt c s hc hs0 G (R:ℂ) := by
  obtain ⟨ht,q,hq,_,he⟩ := jointReplacement_inner_exists c r R a b l u hc hG hl hab hsub hInj hra _ hp hz
  change q.val=innerJointGraph C (s,z.val) at hq
  have heq : q=scale c s (C.chart.symm z).val := Subtype.ext (hq.trans (core_graph_scaled c s C z).symm)
  rw [he,heq]
  change -scaleFluxPotential s G (unscaleActual c s hs0 (scale c s (C.chart.symm z).val))+
    annulusFluxAt c s hc hs0 G (R:ℂ)=_
  have hu : unscaleActual c s hs0 (scale c s (C.chart.symm z).val)=(C.chart.symm z).val := (scaleActualHomeo c s hs0).left_inv _
  rw [hu,scaleFluxInChart_actual s G C z]

theorem wideCoreHamiltonian_normal (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hr : 0<r) (hrR : r≤R) (hra : r^2<a) (haR : a<R^2) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (s : ℝ) (hs : s∈Icc l u) (hs0 : s≠0)
    (C : PrimitiveChart c) (z : C.target) (hz : ‖(innerJointGraph C (s,z.val)).1‖<a) :
    ∃ t : ℂ, spatialHamiltonianField H (s,innerJointGraph C (s,z.val))-
      scaleChartVelocity s C z=scaleChartTangent s C z t := by
  let p := innerJointGraph C (s,z.val)
  let F : P→ℝ := fun q=>H (s,q)
  have hin : ContDiff ℝ ∞ (fun q : P=>(s,q)) := contDiff_const.prodMk contDiff_id
  have hD : DifferentiableAt ℝ F p := (hH.comp hin).differentiable (by simp) p
  have hg := (scaleChartTangent_actual s C z).complexToReal_fderiv'
  have hcomp := hD.hasFDerivAt.comp z.val hg
  have hnear : ∀ᶠ w in 𝓝 z.val, ‖(innerJointGraph C (s,w)).1‖<a := by
    have hx := (((C.dX z z.property).const_mul ((s:ℂ)^2)).continuousAt.norm)
    exact hx.tendsto (Iio_mem_nhds hz)
  have he : (F ∘ fun w : ℂ=>innerJointGraph C (s,w)) =ᶠ[𝓝 z.val]
      fun w=> -scaleFluxInChart s G C w+annulusFluxAt c s hc hs0 G (R:ℂ) := by
    filter_upwards [C.target_open.mem_nhds z.property,hnear] with w hw hwb
    have hmem := wideCoreGraph_mem c r R a b l u hc hG hr hrR haR hab hsub s hs hs0 C ⟨w,hw⟩ hwb
    exact (hpres _ hmem).trans (wideCoreGraph_prescription c r R a b l u hc hG hl hra hab hsub hInj s hs0 C ⟨w,hw⟩ hwb hmem)
  have hh := ((scaleFlux_potential_deriv s hG C z).neg).add_const (annulusFluxAt c s hc hs0 G (R:ℂ))
  have hE := (hcomp.congr_of_eventuallyEq he.symm).fderiv.symm.trans hh.fderiv
  have hTan (v : ℂ) : fderiv ℝ F p (scaleChartTangent s C z v) =
      -fderiv ℝ (scaleFluxInChart s G C) z.val v := by
    have hv := congrArg (fun D : ℂ→L[ℝ]ℝ=>D v) hE
    rw [(scaleFlux_potential_deriv s hG C z).fderiv]
    change (fderiv ℝ F p) ((Complex.reCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)+
      Complex.I • Complex.imCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)) v)=_ at hv
    have hV : ((Complex.reCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)+
      Complex.I • Complex.imCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)) v)=scaleChartTangent s C z v := by
      simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply,Complex.imCLM_apply,scaleChartTangent]
      apply Prod.ext
      · change (v.re:ℂ)*((s:ℂ)^2*C.dx z)+Complex.I*((v.im:ℂ)*((s:ℂ)^2*C.dx z))=((s:ℂ)^2*C.dx z)*v
        calc
          _ = ((s:ℂ)^2*C.dx z)*((v.re:ℂ)+(v.im:ℂ)*Complex.I) := by ring
          _ = _ := by rw [Complex.re_add_im]
      · change (v.re:ℂ)*((s:ℂ)^3*C.dy z)+Complex.I*((v.im:ℂ)*((s:ℂ)^3*C.dy z))=((s:ℂ)^3*C.dy z)*v
        calc
          _ = ((s:ℂ)^3*C.dy z)*((v.re:ℂ)+(v.im:ℂ)*Complex.I) := by ring
          _ = _ := by rw [Complex.re_add_im]
    rw [hV] at hv
    exact hv
  let u : P := ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)
  let X := spatialHamiltonianField H (s,p)
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs0
  have hu : u≠0 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact primitive_chart_tangent_nonzero C z (Prod.ext
      ((mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hn))
      ((mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 hn)))
  have htan (v : ℂ) : v • u=scaleChartTangent s C z v := by
    apply Prod.ext <;> simp [u,scaleChartTangent,smul_eq_mul] <;> ring
  have hw (v : ℂ) : (wedge (X-scaleChartVelocity s C z) (v • u)).re=0 := by
    rw [htan]
    have hX := spatialHamiltonianField_contract H (s,p) (scaleChartTangent s C z v)
    change (wedge X (scaleChartTangent s C z v)).re = _ at hX
    rw [←spatial_fderiv_slice H hH s p, hTan,neg_neg,scaleFlux_matches_symplectic s hG C z v] at hX
    have he' : wedge (X-scaleChartVelocity s C z) (scaleChartTangent s C z v) =
        wedge X (scaleChartTangent s C z v)-wedge (scaleChartVelocity s C z) (scaleChartTangent s C z v) := by
      simp only [wedge,Prod.fst_sub,Prod.snd_sub]; ring
    rw [he',Complex.sub_re,hX,sub_self]
  obtain ⟨t,ht⟩ := wedge_zero_complex_line _ u hu (wedge_real_all_complex_directions _ u hw)
  exact ⟨t,ht.trans (htan t)⟩

#print axioms wideCoreHamiltonian_normal
end ThomasYauPrimitive
