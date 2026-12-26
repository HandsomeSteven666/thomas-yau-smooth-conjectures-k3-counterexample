import AnnulusNormalized
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

theorem ratio_small_of_radius (s r : ℝ) (hr : 0<r) (hs : s^2≤r^2/4)
    (w : ℂ) (hw : r≤‖w‖) : w≠0 ∧ ‖(s:ℂ)^2/w^2‖≤1/4 := by
  have hn : 0<‖w‖ := hr.trans_le hw
  refine ⟨norm_pos_iff.mp hn,?_⟩
  rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (div_le_iff₀ (sq_pos_of_pos hn)).mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr hw) (norm_nonneg w)]

def radialPath (R : ℝ) (w : ℂ) (t : ℝ) : ℂ := ((R+t*(‖w‖-R):ℝ):ℂ)
def arcPath (w : ℂ) (t : ℝ) : ℂ := (‖w‖:ℂ)*Complex.exp (((t*w.arg:ℝ):ℂ)*Complex.I)
def arcSpeed (w : ℂ) (t : ℝ) : ℂ :=
  (‖w‖:ℂ)*(Complex.exp (((t*w.arg:ℝ):ℂ)*Complex.I)*((w.arg:ℂ)*Complex.I))

theorem radialPath_deriv (R : ℝ) (w : ℂ) (t : ℝ) :
    HasDerivAt (radialPath R w) ((‖w‖-R:ℝ):ℂ) t := by
  unfold radialPath
  have h := ((hasDerivAt_id t).mul_const (‖w‖-R)).const_add R
  simpa using h.ofReal_comp

theorem arcPath_deriv (w : ℂ) (t : ℝ) : HasDerivAt (arcPath w) (arcSpeed w t) t := by
  have h := (((hasDerivAt_id t).mul_const w.arg).ofReal_comp).mul_const Complex.I
  convert h.cexp.const_mul (‖w‖:ℂ) using 1 <;> simp [arcPath,arcSpeed,Complex.ofReal_mul]

theorem arcPath_norm (w : ℂ) (t : ℝ) : ‖arcPath w t‖=‖w‖ := by
  rw [arcPath,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,
     abs_of_nonneg (norm_nonneg w),mul_one]

theorem arcSpeed_norm (w : ℂ) (t : ℝ) : ‖arcSpeed w t‖=‖w‖*|w.arg| := by
  rw [arcSpeed,norm_mul,norm_mul,norm_mul,Complex.norm_exp_ofReal_mul_I,Complex.norm_I,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg w),one_mul,mul_one]

theorem normalizedAnnulus_bound (c s r R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hsmall : s^2≤r^2/4)
    (w : ℂ) (hwlo : r≤‖w‖) (hwhi : ‖w‖≤R) :
    ‖normalizedAnnulus c s hc.1 hs G (R:ℂ) w‖ ≤ 4*R^3*s^2*(1+Real.pi) := by
  have hR : 0≤R := (norm_nonneg w).trans hwhi
  let F := normalizedAnnulus c s hc.1 hs G (R:ℂ)
  have hradial : ‖F (radialPath R w 1)-F (radialPath R w 0)‖≤4*R^2*s^2*R := by
    apply annulusPath_bound c s hc hs hG (R:ℂ) (radialPath R w) (fun _ => ((‖w‖-R:ℝ):ℂ)) R R hR
      (fun t _ => radialPath_deriv R w t)
    intro t ht
    have hlow : r≤R+t*(‖w‖-R) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hwhi) (sub_nonneg.mpr ht.2)]
    have hhigh : R+t*(‖w‖-R)≤R := by nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hwhi)]
    have he : ‖radialPath R w t‖=R+t*(‖w‖-R) := by
      rw [radialPath,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hr.le.trans hlow)]
    obtain ⟨hn,hh⟩ := ratio_small_of_radius s r hr hsmall _ (he.symm ▸ hlow)
    refine ⟨hn,hh,he ▸ hhigh,?_⟩
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hwhi)]
    linarith [norm_nonneg w]
  have harc : ‖F (arcPath w 1)-F (arcPath w 0)‖≤4*R^2*s^2*(R*Real.pi) := by
    apply annulusPath_bound c s hc hs hG (R:ℂ) (arcPath w) (arcSpeed w) R (R*Real.pi) hR
      (fun t _ => arcPath_deriv w t)
    intro t ht
    obtain ⟨hn,hh⟩ := ratio_small_of_radius s r hr hsmall (arcPath w t) (by rw [arcPath_norm]; exact hwlo)
    refine ⟨hn,hh,by rw [arcPath_norm]; exact hwhi,?_⟩
    rw [arcSpeed_norm]
    exact mul_le_mul hwhi (Complex.abs_arg_le_pi w) (abs_nonneg _) hR
  have hr0 : radialPath R w 0=(R:ℂ) := by simp [radialPath]
  have hr1 : radialPath R w 1=(‖w‖:ℂ) := by simp [radialPath]
  have ha0 : arcPath w 0=(‖w‖:ℂ) := by simp [arcPath]
  have ha1 : arcPath w 1=w := by simpa [arcPath] using Complex.norm_mul_exp_arg_mul_I w
  rw [hr0,hr1] at hradial
  rw [ha0,ha1] at harc
  have hf0 : F (R:ℂ)=0 := sub_self _
  rw [hf0,sub_zero] at hradial
  change ‖F w‖≤_
  calc
    _ = ‖(F w-F (‖w‖:ℂ))+F (‖w‖:ℂ)‖ := by ring_nf
    _ ≤ ‖F w-F (‖w‖:ℂ)‖+‖F (‖w‖:ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by linarith only [harc,hradial]
#print axioms normalizedAnnulus_bound
end ThomasYauPrimitive
