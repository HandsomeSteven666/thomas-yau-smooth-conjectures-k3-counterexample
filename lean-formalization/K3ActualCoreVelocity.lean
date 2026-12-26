import K3GlobalDarbouxField
import K3JointPrescription
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem spatial_fderiv_slice (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (s : ℝ) (p v : P) :
    fderiv ℝ (fun x : P=>H (s,x)) p v = fderiv ℝ H (s,p) (0,v) := by
  have hin : HasFDerivAt (fun q : P=>(s,q)) (ContinuousLinearMap.inr ℝ ℝ P) p :=
    (hasFDerivAt_const s p).prodMk (hasFDerivAt_id p)
  exact congrArg (fun D : P→L[ℝ]ℝ=>D v) ((hH.differentiable (by simp) (s,p)).hasFDerivAt.comp p hin).fderiv

theorem core_graph_scaled (c s : ℝ) (C : PrimitiveChart c) (z : C.target) :
    (scale c s (C.chart.symm z).val).val=innerJointGraph C (s,z.val) := by
  have hco := C.coordinates z
  apply Prod.ext
  · exact congrArg (fun p : P=>(s:ℂ)^2*p.1) hco
  · exact congrArg (fun p : P=>(s:ℂ)^3*p.2) hco

theorem innerGraphPrescription (c r R a b l u : ℝ) (hc : 0<c)
    (G : Curve c→ℝ) (s : ℝ) (hs : s∈Icc l u) (hs0 : s≠0)
    (C : PrimitiveChart c) (z : C.target) (hz : ‖(innerJointGraph C (s,z.val)).1‖≤r^2) :
    replacementPrescription c r R a b l u hc G (s,innerJointGraph C (s,z.val))=
      -scaleFluxInChart s G C z+annulusFluxAt c s hc hs0 G (R:ℂ) := by
  let p := scale c s (C.chart.symm z).val
  have hp : p.val=innerJointGraph C (s,z.val) := core_graph_scaled c s C z
  have hi : (s,innerJointGraph C (s,z.val))∈jointInnerPiece c r l u :=
    ⟨hs,hz,by rw [←hp]; exact p.property⟩
  rw [replacementPrescription_inner c r R a b l u hc G _ hi hs0]
  have he : (⟨innerJointGraph C (s,z.val),hi.2.2⟩ : Scaled c s)=p := Subtype.ext hp.symm
  rw [he]
  unfold innerPrescription
  have hu : unscaleActual c s hs0 p=(C.chart.symm z).val :=
    (scaleActualHomeo c s hs0).left_inv _
  rw [hu,scaleFluxInChart_actual s G C z]

-- The restriction of the global Hamiltonian supplies the actual normal
-- velocity, independently of how its off-surface extension was chosen.
theorem globalCoreHamiltonian_normal (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (s : ℝ) (hs : s∈Icc l u) (hs0 : s≠0)
    (C : PrimitiveChart c) (z : C.target) (hz : ‖(innerJointGraph C (s,z.val)).1‖<r^2) :
    ∃ t : ℂ, spatialHamiltonianField H (s,innerJointGraph C (s,z.val))-
      scaleChartVelocity s C z=scaleChartTangent s C z t := by
  let p := innerJointGraph C (s,z.val)
  let F : P→ℝ := fun q=>H (s,q)
  have hin : ContDiff ℝ ∞ (fun q : P=>(s,q)) := contDiff_const.prodMk contDiff_id
  have hD : DifferentiableAt ℝ F p := (hH.comp hin).differentiable (by simp) p
  have hg := (scaleChartTangent_actual s C z).complexToReal_fderiv'
  have hcomp := hD.hasFDerivAt.comp z.val hg
  have hnear : ∀ᶠ w in 𝓝 z.val, ‖(innerJointGraph C (s,w)).1‖<r^2 := by
    have hx := (((C.dX z z.property).const_mul ((s:ℂ)^2)).continuousAt.norm)
    exact hx.tendsto (Iio_mem_nhds hz)
  have he : (F ∘ fun w : ℂ=>innerJointGraph C (s,w)) =ᶠ[𝓝 z.val]
      fun w=> -scaleFluxInChart s G C w+annulusFluxAt c s hc hs0 G (R:ℂ) := by
    filter_upwards [C.target_open.mem_nhds z.property,hnear] with w hw hwb
    have hmem : (s,innerJointGraph C (s,w))∈jointReplacement c r R a b l u hc G := by
      left
      exact ⟨hs,hwb.le,by rw [←core_graph_scaled c s C ⟨w,hw⟩]; exact (scale c s (C.chart.symm ⟨w,hw⟩).val).property⟩
    exact (hpres _ hmem).trans (innerGraphPrescription c r R a b l u hc G s hs hs0 C ⟨w,hw⟩ hwb.le)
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

#print axioms globalCoreHamiltonian_normal
end ThomasYauPrimitive
