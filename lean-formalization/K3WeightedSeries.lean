import K3CuspLocalHomeo
import LocalHolomorphicPrimitive
open scoped Topology NNReal ENNReal
noncomputable section
open Set Metric
namespace ThomasYauCuspChart

def weight (n : ℕ) : ℂ := 5/(5+6*((n:ℂ)+1))
def weightedTerm (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  p.coeff (n+1)*weight n*z^(n+1)
def weightedDTerm (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (z : ℂ) : ℂ :=
  p.coeff (n+1)*weight n*((n:ℂ)+1)*z^n
def weightedG (p : FormalMultilinearSeries ℂ ℂ ℂ) (z : ℂ) : ℂ :=
  p.coeff 0+∑' n : ℕ, weightedTerm p n z
def weightedD (p : FormalMultilinearSeries ℂ ℂ ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, weightedDTerm p n z

theorem weightedTerm_deriv (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (z : ℂ) :
    HasDerivAt (weightedTerm p n) (weightedDTerm p n z) z := by
  unfold weightedTerm weightedDTerm
  convert ((hasDerivAt_id z).pow (n+1)).const_mul (p.coeff (n+1)*weight n) using 1
  push_cast
  simp [mul_assoc]

theorem weight_norm_mul_le (n : ℕ) : ‖weight n*((n:ℂ)+1)‖≤1 := by
  have he : weight n*((n:ℂ)+1)=((5*((n:ℝ)+1)/(5+6*((n:ℝ)+1)):ℝ):ℂ) := by
    unfold weight
    push_cast
    ring
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  apply (div_le_iff₀ (by positivity : 0 < 5+6*((n:ℝ)+1))).mpr
  have hn : 0≤(n:ℝ) := Nat.cast_nonneg _
  linarith

theorem weighted_bound (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (r : ℝ) (hr : 0≤r)
    (z : ℂ) (hz : ‖z‖≤r) :
    ‖weightedDTerm p n z‖≤‖p (n+1)‖*r^n := by
  unfold weightedDTerm
  rw [mul_assoc (p.coeff (n+1)) (weight n) _,norm_mul,norm_mul,norm_pow,
    ← FormalMultilinearSeries.norm_apply_eq_norm_coef]
  rw [mul_assoc]
  calc
    _ ≤ ‖p (n+1)‖*(1*r^n) := mul_le_mul_of_nonneg_left
      (mul_le_mul (weight_norm_mul_le n) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) (by norm_num)) (norm_nonneg _)
    _ = _ := by ring

theorem weighted_bound_summable (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ℝ≥0)
    (hr : 0<r) (hR : (r:ℝ≥0∞)<p.radius) :
    Summable (fun n : ℕ => ‖p (n+1)‖*(r:ℝ)^n) := by
  have h := p.summable_norm_mul_pow hR
  have h' := (summable_nat_add_iff 1).mpr h
  have h'' := h'.mul_left ((r:ℝ)⁻¹)
  convert h'' using 1
  funext n
  rw [pow_succ]
  have hn : (r:ℝ)≠0 := by exact_mod_cast hr.ne'
  field_simp [hn]
  ring

theorem weighted_term_relation (p : FormalMultilinearSeries ℂ ℂ ℂ) (n : ℕ) (z : ℂ) :
    weightedTerm p n z+(6/5:ℂ)*z*weightedDTerm p n z=p.coeff (n+1)*z^(n+1) := by
  unfold weightedTerm weightedDTerm weight
  have hn : (5:ℂ)+6*((n:ℂ)+1)≠0 := by
    exact_mod_cast (show (5:ℝ)+6*((n:ℝ)+1)≠0 by positivity)
  rw [pow_succ]
  field_simp [hn]
  <;> ring

theorem weightedSeries_solution {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 R) (r : ℝ≥0)
    (hr : 0<r) (hR : (r:ℝ≥0∞)<R) (z : ℂ) (hz : z∈Metric.ball (0:ℂ) (r:ℝ)) :
    HasDerivAt (weightedG p) (weightedD p z) z ∧
      weightedG p z+(6/5:ℂ)*z*weightedD p z=f z := by
  have hsum := weighted_bound_summable p r hr (hR.trans_le hf.r_le)
  have hbd : ∀ n y, y∈Metric.ball (0:ℂ) (r:ℝ) → ‖weightedDTerm p n y‖≤‖p (n+1)‖*(r:ℝ)^n :=
    fun n y hy => weighted_bound p n r r.property y
      (le_of_lt (by simpa [Metric.mem_ball,dist_zero_right] using hy))
  have h0 : (0:ℂ)∈Metric.ball (0:ℂ) (r:ℝ) := Metric.mem_ball_self (by exact_mod_cast hr)
  have hs0 : Summable (fun n : ℕ => weightedTerm p n 0) := by simpa [weightedTerm] using (summable_zero : Summable (fun _ : ℕ => (0:ℂ)))
  have hg := hasDerivAt_tsum_of_isPreconnected hsum isOpen_ball
      (convex_ball (0:ℂ) (r:ℝ)).isPreconnected
      (fun n y _ => weightedTerm_deriv p n y) hbd h0 hs0 hz
  refine ⟨hg.const_add _,?_⟩
  have hgs := summable_of_summable_hasDerivAt_of_isPreconnected hsum isOpen_ball
      (convex_ball (0:ℂ) (r:ℝ)).isPreconnected
      (fun n y _ => weightedTerm_deriv p n y) hbd h0 hs0 hz
  have hds : Summable (fun n => weightedDTerm p n z) := Summable.of_norm_bounded _ hsum (fun n => hbd n z hz)
  have hzz : z∈EMetric.ball 0 R := by
    apply EMetric.ball_subset_ball hR.le
    rw [Metric.emetric_ball_nnreal]; exact hz
  have hfs := hf.hasSum_sub hzz
  simp only [sub_zero,FormalMultilinearSeries.apply_eq_pow_smul_coeff,smul_eq_mul] at hfs
  have hrel : HasSum (fun n => p.coeff (n+1)*z^(n+1))
      ((∑' n : ℕ,weightedTerm p n z)+(6/5:ℂ)*z*weightedD p z) := by
    convert hgs.hasSum.add (hds.hasSum.mul_left ((6/5:ℂ)*z)) using 1
    funext n
    exact (weighted_term_relation p n z).symm
  have hfs' : HasSum (fun n : ℕ => p.coeff n*z^n) (f z) := by
    simpa only [mul_comm] using hfs
  have he := hfs'.summable.tsum_eq_zero_add
  unfold weightedG
  rw [← hfs'.tsum_eq,he,hrel.tsum_eq,pow_zero,mul_one]
  ring

theorem weightedG_zero (p : FormalMultilinearSeries ℂ ℂ ℂ) : weightedG p 0=p.coeff 0 := by
  simp [weightedG,weightedTerm]
theorem local_weighted_solution (f : ℂ→ℂ) (hf : AnalyticAt ℂ f 0) :
    ∃ (r : ℝ) (g : ℂ→ℂ), 0<r ∧ g 0=f 0 ∧
      ∀ z∈Metric.ball 0 r, DifferentiableAt ℂ g z ∧ g z+(6/5:ℂ)*z*deriv g z=f z := by
  obtain ⟨p,R,hp⟩ := hf
  obtain ⟨r,hr,hR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hrnn : 0<r := by exact_mod_cast hr
  refine ⟨r,weightedG p,hr',?_,?_⟩
  · obtain ⟨hd,he⟩ := weightedSeries_solution hp r hrnn hR 0 (Metric.mem_ball_self hr')
    simpa using he
  · intro z hz
    obtain ⟨hd,he⟩ := weightedSeries_solution hp r hrnn hR z hz
    exact ⟨hd.differentiableAt,by rw [hd.deriv]; exact he⟩

#print axioms weightedSeries_solution
#print axioms local_weighted_solution
end ThomasYauCuspChart
