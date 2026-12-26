import K3GenericVariationalODE
import K3GenericTaylor
import K3GenericGlobalFlow
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology Asymptotics
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem genericForwardFlow_distance (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (L : ℝ≥0) (hL : ∀ t, LipschitzWith L (fun x=>V (t,x)))
    (t s : ℝ) (hts : t≤s) (x y : E) :
    ‖globalBanachFlow V hV hk t y s-globalBanachFlow V hV hk t x s‖≤
      ‖y-x‖*Real.exp ((L:ℝ)*(s-t)) := by
  let f := globalBanachFlow V hV hk t y
  let g := globalBanachFlow V hV hk t x
  have hf (a : ℝ) := globalBanachFlow_deriv V hV hk t y a
  have hg (a : ℝ) := globalBanachFlow_deriv V hV hk t x a
  have he := dist_le_of_trajectories_ODE (v := fun s x=>V (s,x)) (K := L) hL
    (fun a _=>(hf a).continuousAt.continuousWithinAt)
    (fun a _=>(hf a).hasDerivWithinAt)
    (fun a _=>(hg a).continuousAt.continuousWithinAt)
    (fun a _=>(hg a).hasDerivWithinAt)
    (a := t) (b := s) (δ := dist y x)
    (by rw [globalBanachFlow_initial,globalBanachFlow_initial]) s ⟨hts,le_rfl⟩
  simpa only [dist_eq_norm] using he

theorem genericGronwallBound_quadratic (K C d n : ℝ) :
    gronwallBound 0 K (C*n^2) d=gronwallBound 0 K C d*n^2 := by
  by_cases h : K=0
  · simp [h,gronwallBound_K0]
    ring
  · rw [gronwallBound_of_K_ne_0 h,gronwallBound_of_K_ne_0 h]
    field_simp [h]
    ring

theorem genericVariational_is_initial_derivative (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) (x : E)
    (U : ℝ→GenOp E) (hU : U t=ContinuousLinearMap.id ℝ E)
    (hD : ∀ a∈Icc t s, HasDerivWithinAt U
      ((genericTrajectoryLinearization V hV hk t x a).comp (U a)) (Icc t s) a) :
    HasFDerivAt (fun y=>globalBanachFlow V hV hk t y s) (U s) x := by
  obtain ⟨C,L,hC,hL⟩ := compactBanachField_uniform V hV hk
  obtain ⟨M,hM⟩ := genericTrajectoryLinearization_bound V hV hk t x
  obtain ⟨Q,hQ⟩ := genericField_spatial_taylor_bound V hV hk
  let K : ℝ := (Q:ℝ)*Real.exp ((L:ℝ)*(s-t))^2
  let F := globalBanachFlow V hV hk t x
  let A := genericTrajectoryLinearization V hV hk t x
  have hr (h : E) : ‖globalBanachFlow V hV hk t (x+h) s-F s-U s h‖≤
      gronwallBound 0 M K (s-t)*‖h‖^2 := by
    let G := globalBanachFlow V hV hk t (x+h)
    let R : ℝ→E := fun a=>G a-F a-U a h
    let dR : ℝ→E := fun a=>V (a,G a)-V (a,F a)-A a (U a h)
    have hR0 : R t=0 := by
      dsimp [R,G,F]
      rw [globalBanachFlow_initial,globalBanachFlow_initial,hU]
      simp
    have hR (a : ℝ) (ha : a∈Icc t s) : HasDerivWithinAt R (dR a) (Icc t s) a := by
      have h1 := globalBanachFlow_deriv V hV hk t (x+h) a
      have h2 := globalBanachFlow_deriv V hV hk t x a
      have h3 := (hD a ha).clm_apply (hasDerivWithinAt_const a (Icc t s) h)
      have h3' : HasDerivWithinAt (fun a=>U a h) (A a (U a h)) (Icc t s) a := by
        simpa [A] using h3
      exact (h1.hasDerivWithinAt.sub h2.hasDerivWithinAt).sub h3'
    have hbound (a : ℝ) (ha : a∈Icc t s) : ‖dR a‖≤(M:ℝ)*‖R a‖+K*‖h‖^2 := by
      have hdist := genericForwardFlow_distance V hV hk L hL t a ha.1 x (x+h)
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
    rw [genericGronwallBound_quadratic] at hGr
    exact hGr
  apply hasFDerivAt_iff_isLittleO_nhds_zero.mpr
  have hO : (fun h : E=>globalBanachFlow V hV hk t (x+h) s-F s-U s h)
      =O[𝓝 0] (fun h=>‖h‖^2) := by
    apply IsBigO.of_bound (gronwallBound 0 M K (s-t))
    filter_upwards [] with h
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (‖h‖:ℝ))]
    exact hr h
  exact hO.trans_isLittleO (isLittleO_norm_pow_id (by decide : 1<2))

#print axioms genericVariational_is_initial_derivative
end ThomasYauPrimitive
