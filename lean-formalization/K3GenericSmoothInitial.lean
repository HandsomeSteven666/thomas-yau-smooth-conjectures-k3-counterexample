import K3GenericExtendedFlow
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
noncomputable section
namespace ThomasYauPrimitive

universe u

theorem genericFlow_contDiffNat (n : ℕ) :
    ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]
      (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) (t s : ℝ) (_hts : t≤s),
        ContDiff ℝ n (fun x=>globalBanachFlow V hV hk t x s) := by
  induction n with
  | zero =>
    intro E _ _ _ _ V hV hk t s hts
    obtain ⟨C,L,hC,hL⟩ := compactBanachField_uniform V hV hk
    let K : ℝ≥0 := ⟨Real.exp ((L:ℝ)*(s-t)),(Real.exp_pos _).le⟩
    have hLip : LipschitzWith K (fun x=>globalBanachFlow V hV hk t x s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h := genericForwardFlow_distance V hV hk L hL t s hts y x
      simpa [K,dist_eq_norm,mul_comm] using h
    rw [Nat.cast_zero,contDiff_zero]
    exact hLip.continuous
  | succ n ih =>
    intro E _ _ _ _ V hV hk t s hts
    let F : E→E := fun x=>globalBanachFlow V hV hk t x s
    have hdiff : Differentiable ℝ F := by
      intro x
      obtain ⟨U,hU,hD⟩ := genericVariationalODE_exists V hV hk t s hts x
      exact (genericVariational_is_initial_derivative V hV hk t s hts x U hU hD).differentiableAt
    obtain ⟨W,hW,hkW,hDer⟩ := genericExtendedFlow_derivative V hV hk t s hts
    have hWn : ContDiff ℝ n (fun z=>globalBanachFlow W hW hkW t z s) :=
      ih (E × GenOp E) W hW hkW t s hts
    have hin : ContDiff ℝ n (fun x : E=>(x,ContinuousLinearMap.id ℝ E)) := contDiff_id.prodMk contDiff_const
    have hnd : ContDiff ℝ n (fun x : E=>(globalBanachFlow W hW hkW t (x,ContinuousLinearMap.id ℝ E) s).2) :=
      contDiff_snd.comp (hWn.comp hin)
    have he : (fun x : E=>(globalBanachFlow W hW hkW t (x,ContinuousLinearMap.id ℝ E) s).2)=fderiv ℝ F := funext hDer
    rw [he] at hnd
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨hdiff,?_ ,hnd⟩
    intro h
    simp at h

theorem genericFlow_smooth_forward {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]
    (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) :
    ContDiff ℝ ∞ (fun x=>globalBanachFlow V hV hk t x s) := by
  rw [contDiff_infty]
  exact fun n=>genericFlow_contDiffNat n E V hV hk t s hts

#print axioms genericFlow_smooth_forward
end ThomasYauPrimitive
