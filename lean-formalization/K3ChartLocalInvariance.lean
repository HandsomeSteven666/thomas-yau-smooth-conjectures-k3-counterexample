import K3LocalLiftedODE
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem chartLocalInvariance (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V) (hk : HasCompactSupport V)
    (g : ℝ × ℂ→P) (v : ℝ × ℂ→ℂ) (D : Set (ℝ × ℂ)) (hD : IsOpen D)
    (hg : ContDiffOn ℝ ∞ g D) (hv : ContDiffOn ℝ ∞ v D)
    (htrans : ∀ p∈D, fderiv ℝ g p (1,v p)=V (p.1,g p))
    (t : ℝ) (z : ℂ) (ht : (t,z)∈D) :
    ∃ f : ℝ→ℂ, f t=z ∧ ∀ᶠ s in 𝓝 t, (s,f s)∈D ∧
      globalFieldFlow V hV hk t (g (t,z)) s=g (s,f s) := by
  have hv0 := ((hv (t,z) ht).contDiffAt (hD.mem_nhds ht)).of_le (by simp : (1:ℕ∞)≤∞)
  obtain ⟨f,hf,hfD⟩ := localLiftedODE_exists v t z hv0 D (hD.mem_nhds ht)
  let F : ℝ→P := fun s=>g (s,f s)
  have hF : ∀ᶠ s in 𝓝 t, HasDerivAt F (V (s,F s)) s := by
    filter_upwards [hfD] with s hs
    have hpath : HasDerivAt (fun t : ℝ=>(t,f t)) (1,v (s,f s)) s :=
      (hasDerivAt_id s).prodMk hs.2
    have hgD := ((hg (s,f s) hs.1).contDiffAt (hD.mem_nhds hs.1)).differentiableAt (by simp)
    have h := hgD.hasFDerivAt.comp_hasDerivAt s hpath
    rw [htrans _ hs.1] at h
    exact h
  have hinit : F t=g (t,z) := by simp [F,hf]
  have he := liftedODE_matches_global V hV hk t (g (t,z)) F hinit hF
  refine ⟨f,hf,?_⟩
  filter_upwards [hfD,he] with s hs h
  exact ⟨hs.1,h.symm⟩

#print axioms chartLocalInvariance
end ThomasYauPrimitive
