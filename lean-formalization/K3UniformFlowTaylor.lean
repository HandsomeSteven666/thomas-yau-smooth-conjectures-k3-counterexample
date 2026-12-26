import K3FlowInitialDerivative
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology Asymptotics
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive
theorem uniform_variational_remainder (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) :
    ∃ B : ℝ, ∀ (x : P) (U : ℝ→Op), U t=ContinuousLinearMap.id ℝ P →
      (∀ a∈Icc t s, HasDerivWithinAt U
        ((trajectoryLinearization V hV hk t x a).comp (U a)) (Icc t s) a) →
      ∀ h : P, ‖globalFieldFlow V hV hk t (x+h) s-globalFieldFlow V hV hk t x s-U s h‖≤B*‖h‖^2 := by
  obtain ⟨C,L,hC,hL⟩ := compactSmoothField_uniform V hV hk
  have hD : Continuous (fderiv ℝ V) := hV.continuous_fderiv (by simp)
  obtain ⟨M,hM0⟩ := compactSupport_norm_bound (fderiv ℝ V) hD (hk.fderiv ℝ)
  obtain ⟨Q,hQ⟩ := compactField_spatial_taylor_bound V hV hk
  let K : ℝ := (Q:ℝ)*Real.exp ((L:ℝ)*(s-t))^2
  refine ⟨gronwallBound 0 M K (s-t),?_⟩
  intro x U hU hD
  have hM (s : ℝ) : ‖trajectoryLinearization V hV hk t x s‖≤M := by
    unfold trajectoryLinearization spatialLinearization
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ ‖fderiv ℝ V (s,globalFieldFlow V hV hk t x s)‖*1 :=
        mul_le_mul_of_nonneg_left (by apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one; intro y; simp [Prod.norm_def]) (norm_nonneg _)
      _ ≤ M := by rw [mul_one]; exact hM0 _
  let F := globalFieldFlow V hV hk t x
  let A := trajectoryLinearization V hV hk t x
  have hr (h : P) : ‖globalFieldFlow V hV hk t (x+h) s-F s-U s h‖≤
      gronwallBound 0 M K (s-t)*‖h‖^2 := by
    let G := globalFieldFlow V hV hk t (x+h)
    let R : ℝ→P := fun a=>G a-F a-U a h
    let dR : ℝ→P := fun a=>V (a,G a)-V (a,F a)-A a (U a h)
    have hR0 : R t=0 := by
      dsimp [R,G,F]
      rw [globalFieldFlow_initial,globalFieldFlow_initial,hU]
      simp
    have hR (a : ℝ) (ha : a∈Icc t s) : HasDerivWithinAt R (dR a) (Icc t s) a := by
      have h1 := globalFieldFlow_deriv V hV hk t (x+h) a
      have h2 := globalFieldFlow_deriv V hV hk t x a
      have h3 := (hD a ha).clm_apply (hasDerivWithinAt_const a (Icc t s) h)
      have h3' : HasDerivWithinAt (fun a=>U a h) (A a (U a h)) (Icc t s) a := by
        simpa [A] using h3
      exact (h1.hasDerivWithinAt.sub h2.hasDerivWithinAt).sub h3'
    have hbound (a : ℝ) (ha : a∈Icc t s) : ‖dR a‖≤(M:ℝ)*‖R a‖+K*‖h‖^2 := by
      have hdist := forwardFlow_distance V hV hk L hL t a ha.1 x (x+h)
      change ‖G a-F a‖≤‖x+h-x‖*_ at hdist
      rw [add_sub_cancel_left] at hdist
      have hex : Real.exp ((L:ℝ)*(a-t))≤Real.exp ((L:ℝ)*(s-t)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right ha.2 _) L.property)
      have hdist' := hdist.trans (mul_le_mul_of_nonneg_left hex (norm_nonneg h))
      have hsq : ‖G a-F a‖^2≤(‖h‖*Real.exp ((L:ℝ)*(s-t)))^2 := by
        nlinarith [norm_nonneg (G a-F a),mul_nonneg (norm_nonneg h) (Real.exp_pos ((L:ℝ)*(s-t))).le]
      have he : dR a=(V (a,G a)-V (a,F a)-A a (G a-F a))+A a (R a) := by
        dsimp [dR,R]
        simp only [map_sub]
        abel
      rw [he]
      calc
        _ ≤ ‖V (a,G a)-V (a,F a)-A a (G a-F a)‖+‖A a (R a)‖ := norm_add_le _ _
        _ ≤ Q*‖G a-F a‖^2 + M*‖R a‖ := add_le_add (hQ a (F a) (G a))
          (((A a).le_opNorm (R a)).trans (mul_le_mul_of_nonneg_right (hM a) (norm_nonneg _)))
        _ ≤ _ := by
          have he := mul_le_mul_of_nonneg_left hsq Q.property
          dsimp [K]
          rw [mul_pow] at he
          calc
            _ ≤ (Q:ℝ)*(‖h‖^2*Real.exp ((L:ℝ)*(s-t))^2)+M*‖R a‖ := add_le_add_right he _
            _ = _ := by ring
    have hGr := norm_le_gronwallBound_of_norm_deriv_right_le (f := R) (f' := dR)
      (δ := 0) (K := (M:ℝ)) (ε := K*‖h‖^2) (a := t) (b := s)
      (fun a ha=>(hR a ha).continuousWithinAt)
      (fun a ha=>(hR a (Ico_subset_Icc_self ha)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ha))
      (by rw [hR0,norm_zero]) (fun a ha=>hbound a (Ico_subset_Icc_self ha)) s ⟨hts,le_rfl⟩
    rw [gronwallBound_quadratic] at hGr
    exact hGr
  exact hr

theorem actualFlow_uniform_taylor (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) :
    ∃ B : ℝ, ∀ (x h : P), ‖globalFieldFlow V hV hk t (x+h) s-globalFieldFlow V hV hk t x s-
      fderiv ℝ (fun y=>globalFieldFlow V hV hk t y s) x h‖≤B*‖h‖^2 := by
  obtain ⟨B,hB⟩ := uniform_variational_remainder V hV hk t s hts
  refine ⟨B,?_⟩
  intro x h
  obtain ⟨U,hU,hD⟩ := actualVariationalODE_exists V hV hk t s hts x
  rw [(variational_is_initial_derivative V hV hk t s hts x U hU hD).fderiv]
  exact hB x U hU hD h

#print axioms actualFlow_uniform_taylor
end ThomasYauPrimitive
