import K3BanachFieldODE
import K3GlobalFieldFlow
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem compactBanach_Icc_unique (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (a b t : ℝ) (ht : t∈Ioo a b) (f g : ℝ→E)
    (hf : ∀ s∈Icc a b, HasDerivWithinAt f (V (s,f s)) (Icc a b) s)
    (hg : ∀ s∈Icc a b, HasDerivWithinAt g (V (s,g s)) (Icc a b) s)
    (he : f t=g t) : EqOn f g (Icc a b) := by
  obtain ⟨C,L,hC,hL⟩ := compactBanachField_uniform V hV hk
  exact ODE_solution_unique_of_mem_Icc (s := fun _=>univ)
    (fun s _=>(hL s).lipschitzOnWith) ht
    (fun s hs=>(hf s hs).continuousWithinAt)
    (fun s hs=>(hf s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun _ _=>mem_univ _)
    (fun s hs=>(hg s hs).continuousWithinAt)
    (fun s hs=>(hg s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun _ _=>mem_univ _) he

theorem compactBanach_exists_global (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) :
    ∃ f : ℝ→E, f t=x ∧ ∀ s, HasDerivAt f (V (s,f s)) s := by
  let I (n : ℕ) : Set ℝ := Icc (t-((n:ℝ)+1)) (t+((n:ℝ)+1))
  have ht (n : ℕ) : t∈Ioo (t-((n:ℝ)+1)) (t+((n:ℝ)+1)) := by
    constructor <;> linarith [show 0≤(n:ℝ) by positivity]
  have hex (n : ℕ) := compactBanachField_exists_Icc V hV hk _ _ t (Ioo_subset_Icc_self (ht n)) x
  choose f hf0 hfD using hex
  have hmono (n m : ℕ) (hnm : n≤m) : I n⊆I m := by
    have h : (n:ℝ)≤m := by exact_mod_cast hnm
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have heq (n m : ℕ) (hnm : n≤m) : EqOn (f n) (f m) (I n) := by
    apply compactBanach_Icc_unique V hV hk _ _ t (ht n)
    · exact hfD n
    · intro y hy
      exact (hfD m y (hmono n m hnm hy)).mono (hmono n m hnm)
    · rw [hf0 n,hf0 m]
  have hcoh (n m : ℕ) (s : ℝ) (hn : s∈I n) (hm : s∈I m) : f n s=f m s := by
    rcases le_total n m with h|h
    · exact heq n m h hn
    · exact (heq m n h hm).symm
  let N (s : ℝ) : ℕ := ⌈|s-t|⌉₊
  have hN (s : ℝ) : s∈I (N s) := by
    have h : |s-t|≤(N s:ℝ) := Nat.le_ceil _
    have h' := abs_le.mp h
    exact ⟨by linarith [h'.1],by linarith [h'.2]⟩
  let F : ℝ→E := fun s=>f (N s) s
  refine ⟨F,hf0 (N t),?_⟩
  intro s
  have hs : s∈Ioo (t-((N s:ℝ)+1)) (t+((N s:ℝ)+1)) := by
    have h : |s-t|≤(N s:ℝ) := Nat.le_ceil _
    have h' := abs_le.mp h
    exact ⟨by linarith [h'.1],by linarith [h'.2]⟩
  have hnh : I (N s)∈𝓝 s := Icc_mem_nhds hs.1 hs.2
  have hF : F =ᶠ[𝓝 s] f (N s) := by
    filter_upwards [hnh] with y hy
    exact hcoh (N y) (N s) y (hN y) hy
  exact ((hfD (N s) s (hN s)).hasDerivAt hnh).congr_of_eventuallyEq hF

omit [CompleteSpace E] in
theorem compactBanach_unique_global (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (t : ℝ) (f g : ℝ→E) (hf : ∀ s, HasDerivAt f (V (s,f s)) s)
    (hg : ∀ s, HasDerivAt g (V (s,g s)) s) (he : f t=g t) : f=g := by
  obtain ⟨C,L,hC,hL⟩ := compactBanachField_uniform V hV hk
  exact ODE_solution_unique_univ (s := fun _=>univ)
    (fun t=>(hL t).lipschitzOnWith) (fun s=>⟨hf s,mem_univ _⟩) (fun s=>⟨hg s,mem_univ _⟩) he

def globalBanachFlow (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) : ℝ→E :=
  Classical.choose (compactBanach_exists_global V hV hk t x)

theorem globalBanachFlow_initial (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) :
    globalBanachFlow V hV hk t x t=x :=
  (Classical.choose_spec (compactBanach_exists_global V hV hk t x)).1

theorem globalBanachFlow_deriv (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) (s : ℝ) :
    HasDerivAt (globalBanachFlow V hV hk t x)
      (V (s,globalBanachFlow V hV hk t x s)) s :=
  (Classical.choose_spec (compactBanach_exists_global V hV hk t x)).2 s

theorem globalBanachFlow_comp (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s u : ℝ) (x : E) :
    globalBanachFlow V hV hk s (globalBanachFlow V hV hk t x s) u=
      globalBanachFlow V hV hk t x u := by
  have he := compactBanach_unique_global V hV hk s _ _
    (globalBanachFlow_deriv V hV hk s _) (globalBanachFlow_deriv V hV hk t x)
    (globalBanachFlow_initial V hV hk s _)
  exact congrFun he u

theorem globalBanachFlow_stationary (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : E) (hx : ∀ s, V (s,x)=0) :
    globalBanachFlow V hV hk t x=fun _=>x := by
  apply compactBanach_unique_global V hV hk t
  · exact globalBanachFlow_deriv V hV hk t x
  · intro s
    rw [hx]
    exact hasDerivAt_const s x
  · exact globalBanachFlow_initial V hV hk t x

#print axioms compactBanach_exists_global
#print axioms globalBanachFlow_comp
#print axioms globalBanachFlow_stationary
omit [CompleteSpace E] in
theorem compactBanach_unique_Icc_left (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (a b : ℝ) (f g : ℝ→E)
    (hf : ∀ t∈Icc a b, HasDerivWithinAt f (V (t,f t)) (Icc a b) t)
    (hg : ∀ t∈Icc a b, HasDerivWithinAt g (V (t,g t)) (Icc a b) t)
    (he : f a=g a) : EqOn f g (Icc a b) := by
  obtain ⟨C,L,hC,hL⟩ := compactBanachField_uniform V hV hk
  exact ODE_solution_unique hL (fun t ht=>(hf t ht).continuousWithinAt)
    (fun t ht=>(hf t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t ht=>(hg t ht).continuousWithinAt)
    (fun t ht=>(hg t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)) he

theorem generic_flow_agrees_actual (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) :
    globalBanachFlow V hV hk t x=globalFieldFlow V hV hk t x :=
  compactBanach_unique_global V hV hk t _ _ (globalBanachFlow_deriv V hV hk t x)
    (globalFieldFlow_deriv V hV hk t x)
    ((globalBanachFlow_initial V hV hk t x).trans (globalFieldFlow_initial V hV hk t x).symm)

#print axioms generic_flow_agrees_actual
end ThomasYauPrimitive
