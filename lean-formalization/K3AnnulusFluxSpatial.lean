import K3AnnulusFluxTime
open scoped Topology
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def annulusYtimeD (c s : ℝ) (w : ℂ) : ℂ :=
  (3*annulusY c s w-w*deriv (annulusY c s) w)/(s:ℂ)

theorem annulusY_spatial_scaling (c s : ℝ) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    deriv (annulusY c s) w=(s:ℂ)^2*deriv (annulusY c 1) (w/(s:ℂ)) := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  have h := ((annulusY_diff c 1 _ (annulusGood_rescale c s hs w hw)).hasDerivAt.comp w
    ((hasDerivAt_id w).div_const (s:ℂ))).const_mul ((s:ℂ)^3)
  have he : (fun v => (s:ℂ)^3*annulusY c 1 (v/(s:ℂ))) =ᶠ[𝓝 w] annulusY c s := by
    filter_upwards [isOpen_ne.mem_nhds hw.1] with v hv
    rw [annulusY_rescale c s hs v hv]
    field_simp [hn]
  have hd := h.congr_of_eventuallyEq he.symm
  rw [hd.deriv]
  field_simp [hn]; ring

theorem annulusY_time_deriv (c s : ℝ) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    HasDerivAt (fun t : ℝ=>annulusY c t w) (annulusYtimeD c s w) s := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  have h := (annulusY_diff c 1 _ (annulusGood_rescale c s hs w hw)).hasDerivAt.comp s
    (annulusRealParam_deriv s hs w)
  have hp := (((hasDerivAt_id (s:ℂ)).pow 3).comp_ofReal).mul h
  have he : (fun t : ℝ=>annulusY c t w) =ᶠ[𝓝 s] fun t => (t:ℂ)^3*annulusY c 1 (w/(t:ℂ)) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht
    have ht' : (t:ℂ)≠0 := by exact_mod_cast ht
    rw [annulusY_rescale c t ht w hw.1]
    field_simp [ht']
  have hh := hp.congr_of_eventuallyEq he
  convert hh using 1
  unfold annulusYtimeD
  rw [annulusY_spatial_scaling c s hs w hw]
  simp only [id,show (3:ℕ)-1=2 by decide,Nat.cast_ofNat,mul_one,Function.comp_apply]
  rw [annulusY_rescale c s hs w hw.1]
  field_simp [hn]; ring

def annulusFluxAt (c s : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) (w : ℂ) : ℝ :=
  scaleFluxPotential s G (annulusUnscaled c s hc hs w)

theorem annulusUnscaled_y_hasDeriv (c s : ℝ) (hc : 0<c) (hs : s≠0) (w : ℂ) (hw : w∈annulusGood c s) :
    HasDerivAt (fun v => (annulusUnscaled c s hc hs v).val.2)
      (deriv (annulusY c s) w/(s:ℂ)^3) w := by
  apply ((annulusY_diff c s w hw).hasDerivAt.div_const _).congr_of_eventuallyEq
  filter_upwards [isOpen_ne.mem_nhds hw.1] with v hv
  exact congrArg Prod.snd (annulusUnscaled_coords c s hc hs v hv)

theorem annulusFluxAt_spatial_deriv (c s : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    HasFDerivAt (annulusFluxAt c s hc hs G)
      (Complex.reCLM.comp ((-annulusYtimeD c s w*(2*w)) • (1:ℂ→L[ℝ]ℂ))) w := by
  let p := annulusUnscaled c s hc hs w
  have hx := annulusUnscaled_deriv_x c s hc hs w hw
  have hy := annulusUnscaled_y_hasDeriv c s hc hs w hw
  have hg := actual_exact_pullback hc hG (annulusUnscaled c s hc hs) w (2*w/(s:ℂ)^2)
    (annulusUnscaled_cont_at c s hc hs w hw) hx hy.differentiableAt
  have hprod := hx.mul hy
  have hre := Complex.reCLM.hasFDerivAt.comp w hprod.complexToReal_fderiv
  have h := ((hre.const_mul 2).sub (hg.const_mul 5)).const_mul (s^4)
  convert h using 1
  ext v
  change ((-annulusYtimeD c s w*(2*w))*v).re =
    s^4*(2*((2*w/(s:ℂ)^2*p.val.2+p.val.1*(deriv (annulusY c s) w/(s:ℂ)^3))*v).re-
      5*((p.val.2*(2*w/(s:ℂ)^2))*v).re)
  have hp := annulusUnscaled_coords c s hc hs w hw.1
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  have he : (-annulusYtimeD c s w*(2*w))*v =
      (s:ℂ)^4*((2*(2*w/(s:ℂ)^2*p.val.2+p.val.1*(deriv (annulusY c s) w/(s:ℂ)^3))-
        5*(p.val.2*(2*w/(s:ℂ)^2)))*v) := by
    change p.val=(w^2/(s:ℂ)^2,annulusY c s w/(s:ℂ)^3) at hp
    rw [congrArg Prod.fst hp,congrArg Prod.snd hp]
    unfold annulusYtimeD
    field_simp [hn]; ring
  rw [he,show (s:ℂ)^4=((s^4:ℝ):ℂ) by norm_cast,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  norm_num
  ring
  all_goals simp

#print axioms annulusY_time_deriv
#print axioms annulusFluxAt_spatial_deriv
end ThomasYauPrimitive
