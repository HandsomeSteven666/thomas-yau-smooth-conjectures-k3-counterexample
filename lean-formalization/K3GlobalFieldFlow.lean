import K3CompactFieldODE
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem compactField_Icc_unique (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (a b t : ℝ) (ht : t∈Ioo a b) (f g : ℝ→P)
    (hf : ∀ s∈Icc a b, HasDerivWithinAt f (V (s,f s)) (Icc a b) s)
    (hg : ∀ s∈Icc a b, HasDerivWithinAt g (V (s,g s)) (Icc a b) s)
    (he : f t=g t) : EqOn f g (Icc a b) := by
  obtain ⟨C,L,hC,hL⟩ := compactSmoothField_uniform V hV hk
  exact ODE_solution_unique_of_mem_Icc (s := fun _=>univ)
    (fun s _=>(hL s).lipschitzOnWith) ht
    (fun s hs=>(hf s hs).continuousWithinAt)
    (fun s hs=>(hf s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun _ _=>mem_univ _)
    (fun s hs=>(hg s hs).continuousWithinAt)
    (fun s hs=>(hg s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2))
    (fun _ _=>mem_univ _) he

theorem compactField_exists_global (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) :
    ∃ f : ℝ→P, f t=x ∧ ∀ s, HasDerivAt f (V (s,f s)) s := by
  let I (n : ℕ) : Set ℝ := Icc (t-((n:ℝ)+1)) (t+((n:ℝ)+1))
  have ht (n : ℕ) : t∈Ioo (t-((n:ℝ)+1)) (t+((n:ℝ)+1)) := by
    constructor <;> linarith [show 0≤(n:ℝ) by positivity]
  have hex (n : ℕ) := compactSmoothField_exists_Icc V hV hk _ _ t (Ioo_subset_Icc_self (ht n)) x
  choose f hf0 hfD using hex
  have hmono (n m : ℕ) (hnm : n≤m) : I n⊆I m := by
    have h : (n:ℝ)≤m := by exact_mod_cast hnm
    intro y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have heq (n m : ℕ) (hnm : n≤m) : EqOn (f n) (f m) (I n) := by
    apply compactField_Icc_unique V hV hk _ _ t (ht n)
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
  let F : ℝ→P := fun s=>f (N s) s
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

theorem compactField_unique_global (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (t : ℝ) (f g : ℝ→P) (hf : ∀ s, HasDerivAt f (V (s,f s)) s)
    (hg : ∀ s, HasDerivAt g (V (s,g s)) s) (he : f t=g t) : f=g := by
  obtain ⟨C,L,hC,hL⟩ := compactSmoothField_uniform V hV hk
  exact ODE_solution_unique_univ (s := fun _=>univ)
    (fun t=>(hL t).lipschitzOnWith) (fun s=>⟨hf s,mem_univ _⟩) (fun s=>⟨hg s,mem_univ _⟩) he

def globalFieldFlow (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) : ℝ→P :=
  Classical.choose (compactField_exists_global V hV hk t x)

theorem globalFieldFlow_initial (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) :
    globalFieldFlow V hV hk t x t=x :=
  (Classical.choose_spec (compactField_exists_global V hV hk t x)).1

theorem globalFieldFlow_deriv (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) (s : ℝ) :
    HasDerivAt (globalFieldFlow V hV hk t x)
      (V (s,globalFieldFlow V hV hk t x s)) s :=
  (Classical.choose_spec (compactField_exists_global V hV hk t x)).2 s

theorem globalFieldFlow_comp (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s u : ℝ) (x : P) :
    globalFieldFlow V hV hk s (globalFieldFlow V hV hk t x s) u=
      globalFieldFlow V hV hk t x u := by
  have he := compactField_unique_global V hV hk s _ _
    (globalFieldFlow_deriv V hV hk s _) (globalFieldFlow_deriv V hV hk t x)
    (globalFieldFlow_initial V hV hk s _)
  exact congrFun he u

theorem globalFieldFlow_stationary (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) (x : P) (hx : ∀ s, V (s,x)=0) :
    globalFieldFlow V hV hk t x=fun _=>x := by
  apply compactField_unique_global V hV hk t
  · exact globalFieldFlow_deriv V hV hk t x
  · intro s
    rw [hx]
    exact hasDerivAt_const s x
  · exact globalFieldFlow_initial V hV hk t x

#print axioms compactField_exists_global
#print axioms globalFieldFlow_comp
#print axioms globalFieldFlow_stationary
end ThomasYauPrimitive
