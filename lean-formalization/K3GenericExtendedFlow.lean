import K3GenericInitialDerivative
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Topology
noncomputable section
namespace ThomasYauPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

-- A compact smooth extension on the product of the state and its
-- variational operator. The cutoff is in the operator only; the original
-- field and its derivative already have compact joint support.
def genericExtendedField (V : ℝ × E→E) (χ : GenOp E→ℝ) (p : ℝ × (E × GenOp E)) : E × GenOp E :=
  (χ p.2.2 • V (p.1,p.2.1),
    χ p.2.2 • (genericLinearization V (p.1,p.2.1)).comp p.2.2)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem genericExtendedField_smooth (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (χ : GenOp E→ℝ) (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (genericExtendedField V χ) := by
  have hp : ContDiff ℝ ∞ (fun p : ℝ × (E × GenOp E)=>(p.1,p.2.1)) :=
    contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
  have hq : ContDiff ℝ ∞ (fun p : ℝ × (E × GenOp E)=>p.2.2) := contDiff_snd.comp contDiff_snd
  exact ((hχ.comp hq).smul (hV.comp hp)).prodMk
    ((hχ.comp hq).smul (((genericLinearization_smooth V hV).comp hp).clm_comp hq))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem genericExtendedField_compact (V : ℝ × E→E) (hk : HasCompactSupport V)
    (χ : GenOp E→ℝ) (hχ : HasCompactSupport χ) : HasCompactSupport (genericExtendedField V χ) := by
  let K := (fun p : (ℝ × E) × GenOp E=>(p.1.1,p.1.2,p.2)) '' (tsupport V ×ˢ tsupport χ)
  have hK : IsCompact K := (hk.prod hχ).image
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro p hp
  by_contra hn
  have h : (p.1,p.2.1)∉tsupport V ∨ p.2.2∉tsupport χ := by
    by_contra h
    push_neg at h
    exact hn ⟨((p.1,p.2.1),p.2.2),⟨h.1,h.2⟩,rfl⟩
  apply hp
  rcases h with h|h
  · have hzero : V (p.1,p.2.1)=0 := by
      exact not_not.mp (fun hz=>h (subset_closure hz))
    have hD : fderiv ℝ V (p.1,p.2.1)=0 := fderiv_of_not_mem_tsupport ℝ h
    simp [genericExtendedField,genericLinearization,hzero,hD]
  · have hzero : χ p.2.2=0 := by
      exact not_not.mp (fun hz=>h (subset_closure hz))
    simp [genericExtendedField,hzero]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem genericLinearization_global_bound (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) : ∃ M : ℝ≥0, ∀ p, ‖genericLinearization V p‖≤M := by
  have hD : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  obtain ⟨C,hC⟩ := compactSupport_norm_bound (fderiv ℝ V) hD (hk.fderiv ℝ)
  refine ⟨C,?_⟩
  intro p
  unfold genericLinearization
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  calc
    _ ≤ ‖fderiv ℝ V p‖*1 :=
      mul_le_mul_of_nonneg_left (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro y; simp [Prod.norm_def]) (norm_nonneg _)
    _ ≤ C := by rw [mul_one]; exact hC _

-- True expanded flow, whose operator component is exactly the Frechet
-- derivative of the original flow. Cutoff is never reached, by Gronwall.
theorem genericExtendedFlow_derivative (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) :
    ∃ (W : ℝ × (E × GenOp E)→E × GenOp E) (hW : ContDiff ℝ ∞ W) (hkW : HasCompactSupport W),
      ∀ x : E, (globalBanachFlow W hW hkW t (x,ContinuousLinearMap.id ℝ E) s).2 =
        fderiv ℝ (fun y=>globalBanachFlow V hV hk t y s) x := by
  obtain ⟨M,hM⟩ := genericLinearization_global_bound V hV hk
  let R : ℝ := ‖ContinuousLinearMap.id ℝ E‖*Real.exp ((M:ℝ)*(s-t))+1
  have hR : 0<R := by dsimp [R]; positivity
  let K : Set (GenOp E) := closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨J,hJ,hKJ,_⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨χ,hχ,hχ0,hχrange⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ,GenOp E) hK.isClosed hKJ
  have hχs : ContDiff ℝ ∞ (χ : GenOp E→ℝ) := χ.contMDiff.contDiff
  have hχk : HasCompactSupport (χ : GenOp E→ℝ) := by
    apply hJ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hJ.isClosed
    intro p hp
    by_contra h
    exact hp (hχ0 p h)
  let W := genericExtendedField V χ
  let hW := genericExtendedField_smooth V hV χ hχs
  let hkW := genericExtendedField_compact V hk χ hχk
  refine ⟨W,hW,hkW,?_⟩
  intro x
  let F := globalBanachFlow W hW hkW t (x,ContinuousLinearMap.id ℝ E)
  let f : ℝ→E := fun a=>(F a).1
  let U : ℝ→GenOp E := fun a=>(F a).2
  have hF0 := globalBanachFlow_initial W hW hkW t (x,ContinuousLinearMap.id ℝ E)
  have hf0 : f t=x := congrArg Prod.fst hF0
  have hU0 : U t=ContinuousLinearMap.id ℝ E := congrArg Prod.snd hF0
  have hDf (a : ℝ) : HasDerivAt f (χ (U a) • V (a,f a)) a :=
    (globalBanachFlow_deriv W hW hkW t (x,ContinuousLinearMap.id ℝ E) a).fst
  have hDU (a : ℝ) : HasDerivAt U (χ (U a) • (genericLinearization V (a,f a)).comp (U a)) a :=
    (globalBanachFlow_deriv W hW hkW t (x,ContinuousLinearMap.id ℝ E) a).snd
  have hDbound (a : ℝ) : ‖χ (U a) • (genericLinearization V (a,f a)).comp (U a)‖≤(M:ℝ)*‖U a‖ := by
    calc
      _ ≤ ‖χ (U a)‖*‖(genericLinearization V (a,f a)).comp (U a)‖ := norm_smul_le _ _
      _ ≤ 1*‖(genericLinearization V (a,f a)).comp (U a)‖ := by
        rw [Real.norm_of_nonneg (hχrange _).1]
        exact mul_le_mul_of_nonneg_right (hχrange _).2 (norm_nonneg _)
      _ ≤ M*‖U a‖ := by
        rw [one_mul]
        exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _))
  have hUb : ∀ a∈Icc t s, ‖U a‖≤‖ContinuousLinearMap.id ℝ E‖*Real.exp ((M:ℝ)*(a-t)) := by
    have h := norm_le_gronwallBound_of_norm_deriv_right_le
      (f := U) (f' := fun a=>χ (U a) • (genericLinearization V (a,f a)).comp (U a)) (K := (M:ℝ)) (ε := 0) (a := t) (b := s)
      (fun a _=>(hDU a).continuousAt.continuousWithinAt)
      (fun a _=> (hDU a).hasDerivWithinAt)
      (δ := ‖ContinuousLinearMap.id ℝ E‖) (by rw [hU0]) (fun a _=>by simpa using hDbound a)
    intro a ha
    simpa only [gronwallBound_ε0] using h a ha
  have hχ1 (a : ℝ) (ha : a∈Icc t s) : χ (U a)=1 := by
    have hR' : ‖U a‖≤R := by
      refine (hUb a ha).trans ?_
      dsimp [R]
      have hex : Real.exp ((M:ℝ)*(a-t))≤Real.exp ((M:ℝ)*(s-t)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ha.2 _) M.property)
      linarith [mul_le_mul_of_nonneg_left hex (norm_nonneg (ContinuousLinearMap.id ℝ E))]
    exact hχ.self_of_nhdsSet (U a) (by simpa [K,Metric.mem_closedBall,dist_zero_right] using hR')
  have heq : EqOn f (globalBanachFlow V hV hk t x) (Icc t s) := by
    apply compactBanach_unique_Icc_left V hV hk t s
    · intro a ha
      have h := hDf a
      rw [hχ1 a ha,one_smul] at h
      exact h.hasDerivWithinAt
    · exact fun a _=>(globalBanachFlow_deriv V hV hk t x a).hasDerivWithinAt
    · exact hf0.trans (globalBanachFlow_initial V hV hk t x).symm
  have hVard (a : ℝ) (ha : a∈Icc t s) : HasDerivWithinAt U
      ((genericTrajectoryLinearization V hV hk t x a).comp (U a)) (Icc t s) a := by
    have h := hDU a
    rw [hχ1 a ha,one_smul,heq ha] at h
    exact h.hasDerivWithinAt
  exact (genericVariational_is_initial_derivative V hV hk t s hts x U hU0 hVard).fderiv.symm

#print axioms genericExtendedFlow_derivative
end ThomasYauPrimitive
