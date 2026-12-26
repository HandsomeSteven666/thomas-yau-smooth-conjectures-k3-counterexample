import AnnulusCutoffError
open scoped Topology ContDiff
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def fixedAnnulus (r R : ℝ) : Set ℂ := {w | r≤‖w‖ ∧ ‖w‖≤R}

theorem fixedAnnulus_compact (r R : ℝ) : IsCompact (fixedAnnulus r R) := by
  have hc : IsClosed {w : ℂ | r≤‖w‖} := isClosed_le continuous_const continuous_norm
  have he : fixedAnnulus r R=Metric.closedBall 0 R ∩ {w : ℂ | r≤‖w‖} := by
    ext w; simp [fixedAnnulus,Metric.mem_closedBall,dist_zero_right,and_comm]
  rw [he]
  exact (isCompact_closedBall _ _).inter_right hc

theorem radialCoeff_uniform (a b R : ℝ) :
    ∃ M : ℝ, 0≤M ∧ ∀ w∈Metric.closedBall (0:ℂ) R,
      ‖realFormCoeff (fderiv ℝ (radialChi a b) w)‖≤M := by
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp
    (radialChi_smooth a b).contDiffOn).2
  have hg := (realFormCoeff_smooth hD).continuousOn.mono (subset_univ (Metric.closedBall (0:ℂ) R))
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:ℂ) R).exists_bound_of_continuousOn hg
  exact ⟨max 0 M,le_max_left _ _,fun w hw => (hM w hw).trans (le_max_right _ _)⟩

def normalizedCutoff (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) : ℂ→ℂ :=
  cutoffY (normalizedAnnulus c s hc hs G (R:ℂ)) (radialChi a b)

theorem normalizedCutoff_smooth (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (normalizedCutoff c s r R a b hc hs G) (annulusGood c s) :=
  cutoffY_smooth (annulusGood_open c s) (fun _ hw => hw.1)
    (normalizedAnnulus_smooth c s hc hs hG _) (radialChi_smooth a b).contDiffOn

theorem normalizedCutoff_lagrangian (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) (u v : ℂ) :
    ((fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w u)*(2*w)*v -
      (fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w v)*(2*w)*u).re=0 :=
  pointwise_lagrangian (annulusGood_open c s) (fun _ hz => hz.1)
    (normalizedAnnulus_smooth c s hc hs hG _) (radialChi_smooth a b).contDiffOn w hw u v

theorem normalizedCutoff_immersed (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    Function.Injective (fderiv ℝ (fun v : ℂ => (v^2,normalizedCutoff c s r R a b hc hs G v)) w) :=
  graph_immersion_at _ w hw.1
    (((normalizedCutoff_smooth c s r R a b hc hs hG w hw).contDiffAt
      ((annulusGood_open c s).mem_nhds hw)).differentiableAt (by simp))

theorem normalizedCutoff_inner (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hab : a<b) (w : ℂ) (hw : w∈annulusGood c s)
    (hinner : Complex.normSq w<a) :
    normalizedCutoff c s r R a b hc hs G w=annulusY c s w := by
  have hd := normalizedAnnulus_deriv c s hc hs hG (R:ℂ) w hw
  have he : (fun v => radialChi a b v*normalizedAnnulus c s hc hs G (R:ℂ) v) =ᶠ[𝓝 w]
      normalizedAnnulus c s hc hs G (R:ℂ) := by
    filter_upwards [radialChi_inner a b hab w hinner] with v hv
    rw [hv,one_mul]
  have hder := hd.congr_of_eventuallyEq he
  unfold normalizedCutoff
  symm
  apply cutoffY_unique _ _ _ hw.1
  intro v; rw [hder.fderiv]; rfl

theorem normalizedCutoff_outer (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b) (w : ℂ) (hw : w∈annulusGood c s)
    (hout : b<Complex.normSq w) : normalizedCutoff c s r R a b hc hs G w=w^3 :=
  cutoffY_outer _ _ w hw.1 (radialChi_outer a b hab w hout)

theorem exists_uniform_small (r K : ℝ) (hr : 0<r) (hK : 0≤K) :
    ∃ δ>0, ∀ s∈Ioo (0:ℝ) δ, s^2≤r^2/4 ∧ K*s^2<r^3 := by
  have hp : 0<K+1 := by linarith
  let δ := min (r/2) (min 1 (r^3/(K+1)))
  have hδ : 0<δ := lt_min (by positivity) (lt_min one_pos (by positivity))
  refine ⟨δ,hδ,fun s hs => ⟨?_,?_⟩⟩
  have h1 : s<r/2 := hs.2.trans_le (min_le_left _ _)
  · nlinarith [hs.1,mul_nonneg (sub_nonneg.mpr h1.le) hs.1.le]
  have h2 : s<1 := hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : s<r^3/(K+1) := hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have h4 : s*(K+1)<r^3 := (lt_div_iff₀ hp).mp h3
  have hsq : s^2≤s := by nlinarith [mul_nonneg hs.1.le (sub_nonneg.mpr h2.le)]
  nlinarith [mul_le_mul_of_nonneg_left hsq hK]

theorem normalizedCutoff_small (c r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    (hr : 0<r) (hR : r≤R) :
    ∃ δ>0, ∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) δ) {G : Curve c→ℝ}
      (hG : ActualRealExact c G),
      fixedAnnulus r R⊆annulusGood c s ∧
      ∀ w∈fixedAnnulus r R,
        ‖normalizedCutoff c s r R a b hc.1 hs.1.ne' G w-w^3‖ < ‖w^3‖ := by
  obtain ⟨M,hM0,hM⟩ := radialCoeff_uniform a b R
  let K := (4*R^2+4*R^3*(1+Real.pi)*M)/(2*r)
  have hR0 := hr.le.trans hR
  have hK : 0≤K := by dsimp [K]; positivity
  obtain ⟨δ,hδ,hsmall⟩ := exists_uniform_small r K hr hK
  refine ⟨δ,hδ,fun s hs G hG => ⟨?_,?_⟩⟩
  · intro w hw
    obtain ⟨hn,hsm⟩ := ratio_small_of_radius s r hr (hsmall s hs).1 w hw.1
    exact annulusGood_small c s ⟨hc.1.le,hc.2.le⟩ w hn hsm
  · intro w hw
    have hb : w∈Metric.closedBall (0:ℂ) R := by simpa [Metric.mem_closedBall,dist_zero_right] using hw.2
    have h := cutoff_error c s r R a b M hc hs.1.ne' hG hr (hsmall s hs).1 w hw.1 hw.2 (hM w hb)
    change _ ≤ K*s^2 at h
    exact h.trans_lt ((hsmall s hs).2.trans_le (by rw [norm_pow]; gcongr; exact hw.1))

#print axioms radialCoeff_uniform
#print axioms normalizedCutoff_lagrangian
#print axioms normalizedCutoff_inner
#print axioms normalizedCutoff_small
end ThomasYauPrimitive
