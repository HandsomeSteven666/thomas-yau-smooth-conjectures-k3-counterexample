import K3PrimitiveChartSmooth
open scoped Topology
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

-- The actual Hamiltonian vector determined by a real covector on the
-- Darboux plane, with omega=Re(dx wedge dy) and i_X omega=-dH.
def darbouxHamiltonianVector (D : P →L[ℝ] ℝ) : P :=
  (-realFormCoeff (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)),
    realFormCoeff (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)))

theorem darbouxHamiltonianVector_contract (D : P →L[ℝ] ℝ) (v : P) :
    (wedge (darbouxHamiltonianVector D) v).re = -D v := by
  rcases v with ⟨x,y⟩
  have h1 := realFormCoeff_apply (D.comp (ContinuousLinearMap.inl ℝ ℂ ℂ)) x
  have h2 := realFormCoeff_apply (D.comp (ContinuousLinearMap.inr ℝ ℂ ℂ)) y
  change _=D (x,0) at h1
  change _=D (0,y) at h2
  unfold darbouxHamiltonianVector wedge
  simp only [Prod.fst,Prod.snd,neg_mul,Complex.sub_re,Complex.neg_re,h1,h2]
  rw [show (x,y)=((x,0):P)+(0,y) by simp, map_add]
  rw [mul_comm x, h1]
  ring

theorem wedge_real_all_complex_directions (a u : P)
    (h : ∀ v : ℂ, (wedge a (v • u)).re=0) : wedge a u=0 := by
  have h1 := h 1
  simp at h1
  have h2 := h Complex.I
  have he : wedge a (Complex.I • u)=Complex.I*wedge a u := by
    rcases a with ⟨x,y⟩; rcases u with ⟨p,q⟩
    simp [wedge,Complex.real_smul,smul_eq_mul]
    ring
  rw [he] at h2
  apply Complex.ext
  · simpa using h1
  · simp [Complex.mul_re] at h2
    simpa using h2

theorem wedge_zero_complex_line (a u : P) (hu : u≠0) (he : wedge a u=0) :
    ∃ v : ℂ, a=v • u := by
  rcases a with ⟨a,b⟩; rcases u with ⟨x,y⟩
  change a*y-x*b=0 at he
  by_cases hx : x=0
  · have hy : y≠0 := by
      intro h; apply hu; simp [hx,h]
    have ha : a=0 := by
      rw [hx,zero_mul,sub_zero] at he
      exact (mul_eq_zero.mp he).resolve_right hy
    refine ⟨b/y,?_⟩
    apply Prod.ext <;> simp [hx,ha,smul_eq_mul,div_mul_cancel₀ _ hy]
  · refine ⟨a/x,?_⟩
    apply Prod.ext
    · simp [smul_eq_mul,div_mul_cancel₀ _ hx]
    · change b=(a/x)*y
      field_simp [hx]
      linear_combination -he

def ambientUnscaleLinear (s : ℝ) : P →L[ℂ] P :=
  (((s:ℂ)^2)⁻¹ • PX).prod (((s:ℂ)^3)⁻¹ • PY)

theorem ambientUnscaleLinear_graph {c : ℝ} (s : ℝ) (hs : s≠0) (C : PrimitiveChart c) (z : ℂ) :
    ambientUnscaleLinear s (innerJointGraph C (s,z))=(C.X z,C.Y z) := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  apply Prod.ext <;> simp [ambientUnscaleLinear,innerJointGraph,PX,PY,smul_eq_mul,inv_mul_cancel_left₀,pow_ne_zero _ hn]

theorem actual_chart_coord_graph {c : ℝ} (C : PrimitiveChart c) (z : C.target) :
    C.coord (C.X z,C.Y z)=z.val := by
  rw [←C.coordinates z,C.coord_eq,C.chart.apply_symm_apply]

def scaleAmbientCoord {c : ℝ} (s : ℝ) (C : PrimitiveChart c) (p : P) : ℂ :=
  C.coord (ambientUnscaleLinear s p)

def innerHamiltonianExt {c : ℝ} (s : ℝ) (G : Curve c→ℝ) (C : PrimitiveChart c) (p : P) : ℝ :=
  -scaleFluxInChart s G C (scaleAmbientCoord s C p)

theorem innerHamiltonianExt_on_graph {c : ℝ} (s : ℝ) (hs : s≠0) (G : Curve c→ℝ)
    (C : PrimitiveChart c) (z : C.target) :
    innerHamiltonianExt s G C (innerJointGraph C (s,z.val))= -scaleFluxInChart s G C z := by
  rw [innerHamiltonianExt,scaleAmbientCoord,ambientUnscaleLinear_graph s hs C z,actual_chart_coord_graph]

theorem scaleAmbientCoord_diff {c : ℝ} (s : ℝ) (hs : s≠0) (C : PrimitiveChart c) (z : C.target) :
    DifferentiableAt ℂ (scaleAmbientCoord s C) (innerJointGraph C (s,z.val)) := by
  have h := C.coord_diff (C.chart.symm z)
  change DifferentiableAt ℂ C.coord (C.chart.symm z).val.val at h
  rw [show (C.chart.symm z).val.val=(C.X z,C.Y z) from C.coordinates z] at h
  have H : DifferentiableAt ℂ C.coord (ambientUnscaleLinear s (innerJointGraph C (s,z.val))) := by
    rw [ambientUnscaleLinear_graph s hs C z]; exact h
  exact H.comp _ (ambientUnscaleLinear s).differentiableAt

theorem innerHamiltonianExt_diff {c : ℝ} (s : ℝ) (hs : s≠0) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (z : C.target) :
    DifferentiableAt ℝ (innerHamiltonianExt s G C) (innerJointGraph C (s,z.val)) := by
  have h : scaleAmbientCoord s C (innerJointGraph C (s,z.val))=z.val := by
    rw [scaleAmbientCoord,ambientUnscaleLinear_graph s hs C z,actual_chart_coord_graph]
  have hf := (scaleFlux_potential_deriv s hG C z).differentiableAt
  rw [← h] at hf
  exact (hf.comp _ ((scaleAmbientCoord_diff s hs C z).restrictScalars ℝ)).neg

theorem innerHamiltonianExt_tangent {c : ℝ} (s : ℝ) (hs : s≠0) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (z : C.target) (v : ℂ) :
    fderiv ℝ (innerHamiltonianExt s G C) (innerJointGraph C (s,z.val)) (scaleChartTangent s C z v) =
      -fderiv ℝ (scaleFluxInChart s G C) z.val v := by
  have hH := (innerHamiltonianExt_diff s hs hG C z).hasFDerivAt
  have hgraph := (scaleChartTangent_actual s C z).complexToReal_fderiv'
  have hcomp := hH.comp z.val hgraph
  have he : (innerHamiltonianExt s G C ∘ fun z : ℂ => innerJointGraph C (s,z)) =ᶠ[𝓝 z.val]
      fun z => -scaleFluxInChart s G C z := by
    filter_upwards [C.target_open.mem_nhds z.property] with w hw
    exact innerHamiltonianExt_on_graph s hs G C ⟨w,hw⟩
  have hcomp' := hcomp.congr_of_eventuallyEq he.symm
  have hneg := (scaleFlux_potential_deriv s hG C z).neg
  have hEq := congrArg (fun L : ℂ→L[ℝ]ℝ => L v) (hcomp'.fderiv.symm.trans hneg.fderiv)
  rw [(scaleFlux_potential_deriv s hG C z).fderiv]
  change (fderiv ℝ (innerHamiltonianExt s G C) (innerJointGraph C (s,z.val))) _ = _
  -- Expand the actual complex derivative restricted to real scalars.
  have hV : ((Complex.reCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z) +
      Complex.I • Complex.imCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)) v) =
      scaleChartTangent s C z v := by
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
  change (fderiv ℝ (innerHamiltonianExt s G C) (innerJointGraph C (s,z.val)))
    ((Complex.reCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z) +
      Complex.I • Complex.imCLM.smulRight ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)) v) = _ at hEq
  rw [hV] at hEq
  exact hEq

theorem primitive_chart_tangent_nonzero {c : ℝ} (C : PrimitiveChart c) (z : C.target) :
    (C.dx z,C.dy z)≠(0:ℂ × ℂ) := by
  have h := C.coord_diff (C.chart.symm z)
  change DifferentiableAt ℂ C.coord (C.chart.symm z).val.val at h
  rw [show (C.chart.symm z).val.val=(C.X z,C.Y z) from C.coordinates z] at h
  have hG := ((C.dX z z.property).prodMk (C.dY z z.property)).hasFDerivAt
  have hD := h.hasFDerivAt.comp z.val hG
  have he : (C.coord ∘ fun w => (C.X w,C.Y w)) =ᶠ[𝓝 z.val] id := by
    filter_upwards [C.target_open.mem_nhds z.property] with w hw
    exact actual_chart_coord_graph C ⟨w,hw⟩
  have heq := (hD.congr_of_eventuallyEq he.symm).fderiv.symm.trans (hasFDerivAt_id z.val).fderiv
  intro hz
  rw [hz] at heq
  have hev := congrArg (fun L : ℂ→L[ℂ]ℂ=>L 1) heq
  simp at hev

theorem actual_inner_local_Hamiltonian_normal {c : ℝ} (s : ℝ) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (C : PrimitiveChart c) (z : C.target) :
    let H := innerHamiltonianExt s G C
    let p := innerJointGraph C (s,z.val)
    let X := darbouxHamiltonianVector (fderiv ℝ H p)
    (∀ v : P, (wedge X v).re= -fderiv ℝ H p v) ∧
      ∃ t : ℂ, X-scaleChartVelocity s C z=scaleChartTangent s C z t := by
  dsimp only
  refine ⟨darbouxHamiltonianVector_contract _,?_⟩
  let u : P := ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z)
  let X := darbouxHamiltonianVector (fderiv ℝ (innerHamiltonianExt s G C) (innerJointGraph C (s,z.val)))
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  have hu : u≠0 := by
    intro h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hx : C.dx z=0 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero 2 hn)
    have hy : C.dy z=0 := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero 3 hn)
    exact primitive_chart_tangent_nonzero C z (Prod.ext hx hy)
  have htan (v : ℂ) : v • u=scaleChartTangent s C z v := by
    apply Prod.ext <;> simp [u,scaleChartTangent,smul_eq_mul] <;> ring
  have hw (v : ℂ) : (wedge (X-scaleChartVelocity s C z) (v • u)).re=0 := by
    rw [htan]
    have hX := darbouxHamiltonianVector_contract (fderiv ℝ (innerHamiltonianExt s G C) (innerJointGraph C (s,z.val))) (scaleChartTangent s C z v)
    change (wedge X (scaleChartTangent s C z v)).re = _ at hX
    rw [innerHamiltonianExt_tangent s hs hG C z v,neg_neg,scaleFlux_matches_symplectic s hG C z v] at hX
    have he : wedge (X-scaleChartVelocity s C z) (scaleChartTangent s C z v) =
        wedge X (scaleChartTangent s C z v)-wedge (scaleChartVelocity s C z) (scaleChartTangent s C z v) := by
      simp only [wedge,Prod.fst_sub,Prod.snd_sub]; ring
    rw [he,Complex.sub_re,hX,sub_self]
  obtain ⟨t,ht⟩ := wedge_zero_complex_line _ u hu (wedge_real_all_complex_directions _ u hw)
  exact ⟨t,ht.trans (htan t)⟩

#print axioms actual_inner_local_Hamiltonian_normal
end ThomasYauPrimitive
