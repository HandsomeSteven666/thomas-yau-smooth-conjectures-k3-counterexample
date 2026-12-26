import K3InnerFluxExact
open scoped Topology
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths
noncomputable section
namespace ThomasYauPrimitive

theorem annulusRatio_rescale (c s : ℝ) (hs : s≠0) (w : ℂ) (hw : w≠0) :
    annulusRatio c 1 (w/(s:ℂ))=annulusRatio c s w := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  unfold annulusRatio
  push_cast
  field_simp [hw,hn]

theorem annulusY_rescale (c s : ℝ) (hs : s≠0) (w : ℂ) (hw : w≠0) :
    annulusY c 1 (w/(s:ℂ))=annulusY c s w/(s:ℂ)^3 := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  unfold annulusY
  rw [annulusRatio_rescale c s hs w hw]
  field_simp [hn]

theorem annulusGood_rescale (c s : ℝ) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    w/(s:ℂ)∈annulusGood c 1 := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  exact ⟨div_ne_zero hw.1 hn,by rw [annulusRatio_rescale c s hs w hw.1]; exact hw.2⟩

theorem annulusUnscaled_rescale (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) (hw : w≠0) :
    annulusUnscaled c s hc hs w=annulusUnscaled c 1 hc one_ne_zero (w/(s:ℂ)) := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  apply Subtype.ext
  rw [annulusUnscaled_coords c s hc hs w hw,
    annulusUnscaled_coords c 1 hc one_ne_zero _ (div_ne_zero hw hn),annulusY_rescale c s hs w hw]
  apply Prod.ext <;> simp [div_pow]

def annulusTimePrimitive (c : ℝ) (hc : 0<c) (G : Curve c→ℝ) (w : ℂ) (t : ℝ) : ℝ :=
  if ht : t≠0 then annulusPrimitive c t hc ht G w else -(((2:ℂ)/5)*w^5).re

theorem annulusTimePrimitive_eq_eventually (c s : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (w : ℂ) (hw : w≠0) :
    annulusTimePrimitive c hc G w =ᶠ[𝓝 s]
      fun t=>t^5*G (annulusUnscaled c 1 hc one_ne_zero (w/(t:ℂ)))-(((2:ℂ)/5)*w^5).re := by
  filter_upwards [isOpen_ne.mem_nhds hs] with t ht
  rw [annulusTimePrimitive,dif_pos ht,annulusPrimitive,annulusUnscaled_rescale c t hc ht w hw]

theorem annulusRealParam_deriv (s : ℝ) (hs : s≠0) (w : ℂ) :
    HasDerivAt (fun t : ℝ => w/(t:ℂ)) (-w/(s:ℂ)^2) s := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  have h := (hasDerivAt_const (s:ℂ) w).div (hasDerivAt_id (s:ℂ)) hn
  simpa [id] using h.comp_ofReal

theorem annulusTimePrimitive_deriv (c s : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    HasDerivAt (annulusTimePrimitive c hc G w)
      (-scaleFluxPotential s G (annulusUnscaled c s hc hs w)) s := by
  let z := w/(s:ℂ)
  let p := annulusUnscaled c 1 hc one_ne_zero z
  have hg := annulusGood_rescale c s hs w hw
  have h := actual_exact_pullback hc hG (annulusUnscaled c 1 hc one_ne_zero) z (2*z/(1:ℂ)^2)
    (annulusUnscaled_cont_at c 1 hc one_ne_zero z hg)
    (annulusUnscaled_deriv_x c 1 hc one_ne_zero z hg)
    (annulusUnscaled_deriv_y c 1 hc one_ne_zero z hg)
  have h' := h.comp_hasDerivAt s (annulusRealParam_deriv s hs w)
  have he : HasDerivAt (fun t : ℝ => G (annulusUnscaled c 1 hc one_ne_zero (w/(t:ℂ))))
      ((p.val.2*(2*z))*(-w/(s:ℂ)^2)).re s := by
    simpa [z,p] using h'
  have hprod := (((hasDerivAt_id s).pow 5).mul he).sub_const (((2:ℂ)/5)*w^5).re
  have hfinal := hprod.congr_of_eventuallyEq (annulusTimePrimitive_eq_eventually c s hc hs G w hw.1)
  have hp : annulusUnscaled c s hc hs w=p := annulusUnscaled_rescale c s hc hs w hw.1
  have hx : p.val.1=z^2 := by
    have H := congrArg Prod.fst (annulusUnscaled_coords c 1 hc one_ne_zero z hg.1)
    simpa [p] using H
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  have hrel : (s:ℂ)^5*(p.val.2*(2*z)*(-w/(s:ℂ)^2)) =
      -(s:ℂ)^4*(2*(p.val.1*p.val.2)) := by
    rw [hx]
    dsimp [z]
    field_simp [hn]; ring
  have hre : s^5*((p.val.2*(2*z))*(-w/(s:ℂ)^2)).re= -s^4*(2*(p.val.1*p.val.2).re) := by
    have h' := congrArg Complex.re hrel
    rw [show (s:ℂ)^5=((s^5:ℝ):ℂ) by norm_cast,show (s:ℂ)^4=((s^4:ℝ):ℂ) by norm_cast] at h'
    rw [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,neg_mul,Complex.neg_re] at h'
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h' ⊢
    norm_num at h' ⊢
    linarith
  convert hfinal using 1
  rw [hp]
  unfold scaleFluxPotential
  change -(s^4*(2*(p.val.1*p.val.2).re-5*G p)) = _
  dsimp [id]
  change _ = (5:ℝ)*s^4*1*G p+s^5*((p.val.2*(2*z))*(-w/(s:ℂ)^2)).re
  rw [hre]
  simp only [Complex.mul_re]
  ring

def normalizedAnnulusTime (c : ℝ) (hc : 0<c) (G : Curve c→ℝ) (R w : ℂ) (s : ℝ) : ℝ :=
  annulusTimePrimitive c hc G w s-annulusTimePrimitive c hc G R s

theorem normalizedAnnulusTime_deriv (c s : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (R w : ℂ)
    (hR : R∈annulusGood c s) (hw : w∈annulusGood c s) :
    HasDerivAt (normalizedAnnulusTime c hc G R w)
      (-(scaleFluxPotential s G (annulusUnscaled c s hc hs w))+
        scaleFluxPotential s G (annulusUnscaled c s hc hs R)) s := by
  simpa [normalizedAnnulusTime,sub_eq_add_neg] using
    (annulusTimePrimitive_deriv c s hc hs hG w hw).sub (annulusTimePrimitive_deriv c s hc hs hG R hR)

#print axioms annulusTimePrimitive_deriv
#print axioms normalizedAnnulusTime_deriv
end ThomasYauPrimitive
