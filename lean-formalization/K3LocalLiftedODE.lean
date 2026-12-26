import K3GlobalFieldFlow
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

-- Genuine non-autonomous local ODE by adjoining the time coordinate.
theorem localLiftedODE_exists (v : ℝ × ℂ→ℂ) (t : ℝ) (z : ℂ)
    (hv : ContDiffAt ℝ 1 v (t,z)) (U : Set (ℝ × ℂ)) (hU : U∈𝓝 (t,z)) :
    ∃ f : ℝ→ℂ, f t=z ∧ ∀ᶠ s in 𝓝 t,
      (s,f s)∈U ∧ HasDerivAt f (v (s,f s)) s := by
  let V : ℝ × ℂ→ℝ × ℂ := fun p=>(1,v p)
  have hV : ContDiffAt ℝ 1 V (t,z) := contDiffAt_const.prodMk hv
  obtain ⟨p,hp,ε,hε,hD⟩ := exists_forall_hasDerivAt_Ioo_eq_of_contDiffAt t hV
  have ht : t∈Ioo (t-ε) (t+ε) := by constructor <;> linarith
  let F : ℝ→ℝ := fun s=>(p s).1
  let f : ℝ→ℂ := fun s=>(p s).2
  have hF (s : ℝ) (hs : s∈Ioo (t-ε) (t+ε)) : HasDerivAt F 1 s :=
    (hD s hs).fst
  have hinit : F t=t := congrArg Prod.fst hp
  have heq : EqOn F id (Ioo (t-ε) (t+ε)) := by
    apply ODE_solution_unique_of_mem_Ioo (v := fun _ (_ : ℝ)=>1) (s := fun _=>univ) (K := 0)
    · intro u hu; exact (LipschitzWith.const _).lipschitzOnWith
    · exact ht
    · exact fun s hs=>⟨hF s hs,mem_univ _⟩
    · intro s hs
      exact ⟨hasDerivAt_id s,mem_univ _⟩
    · exact hinit
  have hpcont := (hD t ht).continuousAt
  have hU' : U∈𝓝 (p t) := by rw [hp]; exact hU
  refine ⟨f,congrArg Prod.snd hp,?_⟩
  filter_upwards [isOpen_Ioo.mem_nhds ht,hpcont.tendsto hU'] with s hs hu
  have hpval : p s=(s,f s) := Prod.ext (heq hs) rfl
  change p s∈U at hu
  rw [hpval] at hu
  have hf := (hD s hs).snd
  change HasDerivAt f (v (p s)) s at hf
  rw [hpval] at hf
  exact ⟨hu,hf⟩

-- Local lift into the ambient trajectory identified by global uniqueness.
theorem liftedODE_matches_global (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) (f : ℝ→P) (hinit : f t=x)
    (hf : ∀ᶠ s in 𝓝 t, HasDerivAt f (V (s,f s)) s) :
    f =ᶠ[𝓝 t] globalFieldFlow V hV hk t x := by
  obtain ⟨C,L,hC,hL⟩ := compactSmoothField_uniform V hV hk
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hf
  have ht : t∈Ioo (t-ε) (t+ε) := by constructor <;> linarith
  have he : EqOn f (globalFieldFlow V hV hk t x) (Ioo (t-ε) (t+ε)) := by
    apply ODE_solution_unique_of_mem_Ioo (s := fun _=>univ) (K := L) (v := fun s y=>V (s,y))
    · exact fun s _=>(hL s).lipschitzOnWith
    · exact ht
    · intro s hs
      have hs' : s∈Metric.ball t ε := by rw [Real.ball_eq_Ioo]; exact hs
      exact ⟨hball hs',mem_univ _⟩
    · exact fun s _=>⟨globalFieldFlow_deriv V hV hk t x s,mem_univ _⟩
    · exact hinit.trans (globalFieldFlow_initial V hV hk t x).symm
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact he hs

#print axioms localLiftedODE_exists
#print axioms liftedODE_matches_global
end ThomasYauPrimitive
