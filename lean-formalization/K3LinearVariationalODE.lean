import K3BanachFieldODE
import K3TrajectorySmooth
import K3HamiltonianLinearization
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

abbrev Op := P→L[ℝ]P

-- Exact linear variational ODE on a prescribed forward interval.  A
-- bounded smooth truncation has a complete solution; Gronwall proves the
-- solution never reaches the truncation.  No ODE existence is assumed.
theorem linearVariational_exists (A : ℝ→Op) (hA : ContDiff ℝ ∞ A)
    (M : ℝ≥0) (hM : ∀ s, ‖A s‖≤M) (t s : ℝ) (hts : t≤s) :
    ∃ U : ℝ→Op, U t=ContinuousLinearMap.id ℝ P ∧
      ∀ a∈Icc t s, HasDerivWithinAt U ((A a).comp (U a)) (Icc t s) a := by
  let R : ℝ := ‖ContinuousLinearMap.id ℝ P‖*Real.exp ((M:ℝ)*(s-t))+1
  have hR : 0<R := by dsimp [R]; positivity
  let K : Set (ℝ × Op) := Icc t s ×ˢ closedBall 0 R
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨J,hJ,hKJ,_⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨χ,hχ,hχ0,hχrange⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ,ℝ × Op) hK.isClosed hKJ
  let F : ℝ × Op→Op := fun p=>χ p • (A p.1).comp p.2
  have hF : ContDiff ℝ ∞ F := χ.contMDiff.contDiff.smul
    ((hA.comp contDiff_fst).clm_comp contDiff_snd)
  have hFK : HasCompactSupport F := by
    apply hJ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hJ.isClosed
    intro p hp
    by_contra hn
    apply hp
    change χ p • (A p.1).comp p.2=0
    rw [hχ0 p hn]
    exact zero_smul ℝ ((A p.1).comp p.2)
  obtain ⟨U,hU,hD⟩ := compactBanachField_exists_Icc F hF hFK t s t ⟨le_rfl,hts⟩ (ContinuousLinearMap.id ℝ P)
  have hDbound (a : ℝ) : ‖F (a,U a)‖≤(M:ℝ)*‖U a‖ := by
    change ‖χ (a,U a) • (A a).comp (U a)‖≤_
    calc
      _ ≤ ‖χ (a,U a)‖*‖(A a).comp (U a)‖ := norm_smul_le _ _
      _ ≤ 1*‖(A a).comp (U a)‖ := by
        rw [Real.norm_of_nonneg (hχrange _).1]
        exact mul_le_mul_of_nonneg_right (hχrange _).2 (norm_nonneg _)
      _ ≤ M*‖U a‖ := by
        rw [one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _))
  have hUb : ∀ a∈Icc t s, ‖U a‖≤‖ContinuousLinearMap.id ℝ P‖*Real.exp ((M:ℝ)*(a-t)) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := U) (f' := fun a=>F (a,U a)) (K := (M:ℝ)) (ε := 0)
      (fun a ha=>(hD a ha).continuousWithinAt)
      (fun a ha=> (hD a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
      (δ := ‖ContinuousLinearMap.id ℝ P‖) (by rw [hU]) (fun a _=>by simpa using hDbound a)
    intro a ha
    simpa only [gronwallBound_ε0] using h a ha
  refine ⟨U,hU,?_⟩
  intro a ha
  have hR' : ‖U a‖≤R := by
    refine (hUb a ha).trans ?_
    dsimp [R]
    have he : Real.exp ((M:ℝ)*(a-t))≤Real.exp ((M:ℝ)*(s-t)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ha.2 _) M.property)
    linarith [mul_le_mul_of_nonneg_left he (norm_nonneg (ContinuousLinearMap.id ℝ P))]
  have hka : (a,U a)∈K := ⟨ha,by simpa [Metric.mem_closedBall,dist_zero_right] using hR'⟩
  have hχ1 := hχ.self_of_nhdsSet (a,U a) hka
  have hder := hD a ha
  change HasDerivWithinAt U (χ (a,U a) • (A a).comp (U a)) (Icc t s) a at hder
  rw [hχ1,one_smul] at hder
  exact hder

def trajectoryLinearization (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) (s : ℝ) : Op :=
  spatialLinearization V (s,globalFieldFlow V hV hk t x s)

theorem trajectoryLinearization_smooth (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) :
    ContDiff ℝ ∞ (trajectoryLinearization V hV hk t x) :=
  (spatialLinearization_smooth V hV).comp (contDiff_id.prodMk (globalTrajectory_smooth V hV hk t x))

theorem trajectoryLinearization_bound (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) :
    ∃ M : ℝ≥0, ∀ s, ‖trajectoryLinearization V hV hk t x s‖≤M := by
  have hD : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := compactSupport_norm_bound (fderiv ℝ V) hD (hk.fderiv ℝ)
  refine ⟨C,?_⟩
  intro s
  unfold trajectoryLinearization spatialLinearization
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ ‖fderiv ℝ V (s,globalFieldFlow V hV hk t x s)‖*1 :=
      mul_le_mul_of_nonneg_left (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro y; simp [Prod.norm_def]) (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC _

theorem actualVariationalODE_exists (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) (x : P) :
    ∃ U : ℝ→Op, U t=ContinuousLinearMap.id ℝ P ∧
      ∀ a∈Icc t s, HasDerivWithinAt U ((trajectoryLinearization V hV hk t x a).comp (U a)) (Icc t s) a := by
  obtain ⟨M,hM⟩ := trajectoryLinearization_bound V hV hk t x
  exact linearVariational_exists _ (trajectoryLinearization_smooth V hV hk t x) M hM t s hts

#print axioms linearVariational_exists
#print axioms actualVariationalODE_exists
end ThomasYauPrimitive
