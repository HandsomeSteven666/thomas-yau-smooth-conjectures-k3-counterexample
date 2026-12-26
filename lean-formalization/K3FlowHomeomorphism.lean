import K3GlobalFieldFlow
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem globalFieldFlow_lipschitz (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (t s : ℝ) : ∃ K : ℝ≥0, LipschitzWith K (fun x=>globalFieldFlow V hV hk t x s) := by
  obtain ⟨C,L,hC,hL⟩ := compactSmoothField_uniform V hV hk
  let K : ℝ≥0 := ⟨Real.exp ((L:ℝ)*|s-t|), (Real.exp_pos _).le⟩
  refine ⟨K,LipschitzWith.of_dist_le_mul ?_⟩
  intro x y
  let f := globalFieldFlow V hV hk t x
  let g := globalFieldFlow V hV hk t y
  have hfx := globalFieldFlow_initial V hV hk t x
  have hgy := globalFieldFlow_initial V hV hk t y
  have hf (u : ℝ) : HasDerivAt f (V (u,f u)) u := globalFieldFlow_deriv V hV hk t x u
  have hg (u : ℝ) : HasDerivAt g (V (u,g u)) u := globalFieldFlow_deriv V hV hk t y u
  by_cases hts : t≤s
  · have he := dist_le_of_trajectories_ODE (v := fun t x=>V (t,x)) (K := L)
      hL (fun u _=>(hf u).continuousAt.continuousWithinAt)
      (fun u _=>(hf u).hasDerivWithinAt)
      (fun u _=>(hg u).continuousAt.continuousWithinAt)
      (fun u _=>(hg u).hasDerivWithinAt)
      (a := t) (b := s) (δ := dist x y)
      (by change dist (globalFieldFlow V hV hk t x t) (globalFieldFlow V hV hk t y t)≤dist x y; rw [hfx,hgy]) s ⟨hts,le_rfl⟩
    change dist (f s) (g s)≤Real.exp ((L:ℝ)*|s-t|)*dist x y
    rw [abs_of_nonneg (sub_nonneg.mpr hts),mul_comm]
    exact he
  · have hst := le_of_not_ge hts
    let F : ℝ→P := fun u=>f (-u)
    let G : ℝ→P := fun u=>g (-u)
    let W : ℝ→P→P := fun u x=> -V (-u,x)
    have hW (u : ℝ) : LipschitzWith L (W u) := (hL (-u)).neg
    have hF (u : ℝ) : HasDerivAt F (W u (F u)) u := by
      have he := (hf (-u)).scomp u (hasDerivAt_neg u)
      simpa [F,W] using he
    have hG (u : ℝ) : HasDerivAt G (W u (G u)) u := by
      have he := (hg (-u)).scomp u (hasDerivAt_neg u)
      simpa [G,W] using he
    have he := dist_le_of_trajectories_ODE (v := W) (K := L)
      hW (fun u _=>(hF u).continuousAt.continuousWithinAt)
      (fun u _=>(hF u).hasDerivWithinAt)
      (fun u _=>(hG u).continuousAt.continuousWithinAt)
      (fun u _=>(hG u).hasDerivWithinAt)
      (a := -t) (b := -s) (δ := dist x y)
      (by simp [F,G,f,g,globalFieldFlow_initial]) (-s) ⟨by linarith,le_rfl⟩
    change dist (f s) (g s)≤Real.exp ((L:ℝ)*|s-t|)*dist x y
    rw [abs_of_nonpos (sub_nonpos.mpr hst),mul_comm]
    simpa [F,G,neg_sub_neg,sub_eq_add_neg,add_comm] using he

def globalFieldFlowHomeo (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (t s : ℝ) : P ≃ₜ P where
  toFun x := globalFieldFlow V hV hk t x s
  invFun x := globalFieldFlow V hV hk s x t
  left_inv x := (globalFieldFlow_comp V hV hk t s t x).trans (globalFieldFlow_initial V hV hk t x)
  right_inv x := (globalFieldFlow_comp V hV hk s t s x).trans (globalFieldFlow_initial V hV hk s x)
  continuous_toFun := by
    obtain ⟨K,hK⟩ := globalFieldFlow_lipschitz V hV hk t s
    exact hK.continuous
  continuous_invFun := by
    obtain ⟨K,hK⟩ := globalFieldFlow_lipschitz V hV hk s t
    exact hK.continuous

#print axioms globalFieldFlowHomeo
end ThomasYauPrimitive
