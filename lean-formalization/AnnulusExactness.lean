import ExactPullback
open scoped Topology
noncomputable section
open Set Filter Classical
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive
def annulusRatio (c s : ℝ) (w : ℂ) : ℂ :=
  (1+(c:ℂ)*(s:ℂ)^2/w^2)*(1+(s:ℂ)^4/w^4)
def annulusY (c s : ℝ) (w : ℂ) : ℂ :=
  w^3*root (annulusRatio c s w)
def annulusGood (c s : ℝ) : Set ℂ := {w | w≠0 ∧ 0<(annulusRatio c s w).re}
theorem annulusY_actual_sq (c s : ℝ) (w : ℂ) (hw : w≠0) :
    annulusY c s w ^2=(w^2+(c:ℂ)*(s:ℂ)^2)*(w^4+(s:ℂ)^4) := by
  unfold annulusY annulusRatio
  rw [mul_pow,root_sq]
  field_simp [hw]
  <;> ring
theorem annulusRatio_diff (c s : ℝ) (w : ℂ) (hw : w≠0) :
    DifferentiableAt ℂ (annulusRatio c s) w := by
  unfold annulusRatio
  have h2 : DifferentiableAt ℂ (fun v : ℂ => (c:ℂ)*(s:ℂ)^2/v^2) w :=
    (differentiableAt_const _).div (differentiableAt_id.pow _) (pow_ne_zero _ hw)
  have h4 : DifferentiableAt ℂ (fun v : ℂ => (s:ℂ)^4/v^4) w :=
    (differentiableAt_const _).div (differentiableAt_id.pow _) (pow_ne_zero _ hw)
  exact (h2.const_add 1).mul (h4.const_add 1)
theorem annulusY_diff (c s : ℝ) (w : ℂ) (hw : w∈annulusGood c s) :
    DifferentiableAt ℂ (annulusY c s) w := by
  unfold annulusY root
  exact differentiableAt_id.pow 3 |>.mul ((annulusRatio_diff c s w hw.1).cpow_const (Or.inl hw.2))
def annulusLift (c s : ℝ) (hc : 0<c) (w : ℂ) : Scaled c s :=
  if hw : w≠0 then ⟨(w^2,annulusY c s w),by
    change annulusY c s w ^2=(w^2+(c:ℂ)*(s:ℂ)^2)*((w^2)^2+(s:ℂ)^4)
    rw [annulusY_actual_sq c s w hw]
    ring⟩
  else scale c s (horizontal c hc.le 0)
def annulusUnscaled (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) : Curve c :=
  unscaleActual c s hs (annulusLift c s hc w)
theorem annulusUnscaled_coords (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) (hw : w≠0) :
    (annulusUnscaled c s hc hs w).val=(w^2/(s:ℂ)^2,annulusY c s w/(s:ℂ)^3) := by
  unfold annulusUnscaled annulusLift
  rw [dif_pos hw]
  rfl
theorem annulusUnscaled_deriv_x (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    HasDerivAt (fun v => (annulusUnscaled c s hc hs v).val.1) (2*w/(s:ℂ)^2) w := by
  have hd := ((hasDerivAt_id w).pow 2).div_const ((s:ℂ)^2)
  have he : (fun v => (annulusUnscaled c s hc hs v).val.1) =ᶠ[𝓝 w] fun v => v^2/(s:ℂ)^2 := by
    filter_upwards [isOpen_ne.mem_nhds hw.1] with v hv
    exact congrArg Prod.fst (annulusUnscaled_coords c s hc hs v hv)
  convert hd.congr_of_eventuallyEq he using 1 <;> simp
theorem annulusUnscaled_deriv_y (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    DifferentiableAt ℂ (fun v => (annulusUnscaled c s hc hs v).val.2) w := by
  have hd := ((annulusY_diff c s w hw).div_const ((s:ℂ)^3)).hasDerivAt
  have he : (fun v => (annulusUnscaled c s hc hs v).val.2) =ᶠ[𝓝 w] fun v => annulusY c s v/(s:ℂ)^3 := by
    filter_upwards [isOpen_ne.mem_nhds hw.1] with v hv
    exact congrArg Prod.snd (annulusUnscaled_coords c s hc hs v hv)
  exact (hd.congr_of_eventuallyEq he).differentiableAt
theorem annulusUnscaled_cont_at (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    ContinuousAt (annulusUnscaled c s hc hs) w := by
  apply tendsto_subtype_rng.mpr
  exact ((annulusUnscaled_deriv_x c s hc hs w hw).continuousAt.prodMk
    (annulusUnscaled_deriv_y c s hc hs w hw).continuousAt)
def annulusPrimitive (c s : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) (w : ℂ) : ℝ :=
  s^5*G (annulusUnscaled c s hc hs w)-(((2:ℂ)/5)*w^5).re
theorem cuspPrimitive_deriv (w : ℂ) :
    HasDerivAt (fun v : ℂ => ((2:ℂ)/5)*v^5) (2*w^4) w := by
  convert ((hasDerivAt_id w).pow 5).const_mul ((2:ℂ)/5) using 1 <;> simp <;> ring
theorem annulusPrimitive_deriv (c s : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    HasFDerivAt (annulusPrimitive c s hc hs G)
      (Complex.reCLM.comp (((annulusY c s w-w^3)*(2*w)) • (1 : ℂ→L[ℝ]ℂ))) w := by
  have h := actual_exact_pullback hc hG (annulusUnscaled c s hc hs) w (2*w/(s:ℂ)^2)
    (annulusUnscaled_cont_at c s hc hs w hw) (annulusUnscaled_deriv_x c s hc hs w hw)
    (annulusUnscaled_deriv_y c s hc hs w hw)
  have h' := h.const_mul (s^5)
  have h0 := Complex.reCLM.hasFDerivAt.comp w (cuspPrimitive_deriv w).complexToReal_fderiv
  have hd := h'.sub h0
  convert hd using 1
  ext v
  change (((annulusY c s w-w^3)*(2*w))*v).re=
    s^5*(((annulusUnscaled c s hc hs w).val.2*(2*w/(s:ℂ)^2))*v).re-((2*w^4)*v).re
  rw [show (annulusUnscaled c s hc hs w).val.2=annulusY c s w/(s:ℂ)^3 from congrArg Prod.snd (annulusUnscaled_coords c s hc hs w hw.1)]
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  rw [show (((annulusY c s w/(s:ℂ)^3)*(2*w/(s:ℂ)^2))*v)=(annulusY c s w*(2*w)*v)/(s:ℂ)^5 by field_simp [hn] <;> ring <;> simp]
  -- multiply by the real scale as an actual complex scalar, cancel exactly
  have he : s^5*((annulusY c s w*(2*w)*v)/(s:ℂ)^5).re=(annulusY c s w*(2*w)*v).re := by
    have hc' : (s:ℂ)^5*((annulusY c s w*(2*w)*v)/(s:ℂ)^5)=annulusY c s w*(2*w)*v := by field_simp [hn]
    have he' := congrArg Complex.re hc'
    rw [← Complex.ofReal_pow] at he'
    rw [← Complex.ofReal_pow]
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using he'
  rw [he]
  have he2 : ((annulusY c s w-w^3)*(2*w))*v=annulusY c s w*(2*w)*v-(2*w^4)*v := by ring
  rw [he2,Complex.sub_re]
#print axioms annulusY_actual_sq
#print axioms annulusUnscaled_deriv_x
#print axioms annulusPrimitive_deriv
end ThomasYauPrimitive
end
