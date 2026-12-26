import K3WeightedJacobian
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
open scoped Topology ContDiff
noncomputable section
open Set Metric Filter Topology
namespace ThomasYauCuspChart

def scalarLinearEquiv (a : ℂ) (ha : a≠0) : ℂ ≃L[ℂ] ℂ where
  toFun z := a*z
  invFun z := z/a
  left_inv z := by field_simp [ha]
  right_inv z := by field_simp [ha]
  map_add' x y := by ring
  map_smul' c x := by simp [smul_eq_mul]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def weightedLinearEquiv (q : ℂ→ℂ) (h : q 0≠0) : P ≃L[ℂ] P :=
  (scalarLinearEquiv ((q 0)^2) (pow_ne_zero _ h)).prod (scalarLinearEquiv ((q 0)^3) (pow_ne_zero _ h))

theorem weightedLinearEquiv_eq (q : ℂ→ℂ) (h : q 0≠0) :
    (weightedLinearEquiv q h : P→L[ℂ]P)=weightedMapD q 0 := by
  apply ContinuousLinearMap.ext
  intro v
  cases v with | mk x y =>
  simp [weightedLinearEquiv,scalarLinearEquiv,weightedMapD,defectD,PX,PY,cuspDefect]
  constructor <;> rfl

theorem defect_contdiff : ContDiff ℂ ∞ cuspDefect := by unfold cuspDefect; fun_prop
theorem weightedMap_contdiffAt_zero (q : ℂ→ℂ) (r : ℝ) (hr : 0<r)
    (h : ∀ z∈Metric.ball 0 r, DifferentiableAt ℂ q z) :
    ContDiffAt ℂ 1 (weightedMap q) 0 := by
  have hd : DifferentiableOn ℂ q (Metric.ball 0 r) := fun z hz => (h z hz).differentiableWithinAt
  have hq := (hd.contDiffOn isOpen_ball 0 (Metric.mem_ball_self hr)).contDiffAt
    (Metric.ball_mem_nhds 0 hr) (n:=1)
  have he : cuspDefect (0:P)=0 := by simp [cuspDefect]
  have hd0 : ContDiffAt ℂ 1 cuspDefect 0 := defect_contdiff.of_le (by norm_num)
    |>.contDiffAt
  have hg : ContDiffAt ℂ 1 (fun p => q (cuspDefect p)) 0 := by
    apply ContDiffAt.comp (x:=0) _ hd0
    rw [he]; exact hq
  have hx : ContDiffAt ℂ 1 (fun p : P => p.1) 0 := contDiff_fst.contDiffAt
  have hy : ContDiffAt ℂ 1 (fun p : P => p.2) 0 := contDiff_snd.contDiffAt
  exact (hx.mul (hg.pow 2)).prodMk (hy.mul (hg.pow 3))

theorem weightedMap_zero (q : ℂ→ℂ) : weightedMap q 0=0 := by simp [weightedMap]

theorem actual_darboux_homeo (k : ℂ) (hk : k≠0) :
    ∃ (q : ℂ→ℂ) (e : PartialHomeomorph P P),
      0∈e.source ∧ 0∈e.target ∧ (e : P→P)=weightedMap q ∧
      e.source⊆cuspPlaneOpen ∧
      ∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p ∧
        (cuspDefect (e p)=0 ↔ cuspDefect p=0) ∧
        ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
  obtain ⟨r,g,q,hr,hg0,h⟩ := actual_weighted_fifth_root k hk
  have hq0 := (h 0 (Metric.mem_ball_self hr)).1
  have hd := weightedMap_deriv q (0:P) (by simpa [cuspDefect] using (h 0 (Metric.mem_ball_self hr)).2.1)
  have hstrict := (weightedMap_contdiffAt_zero q r hr (fun z hz => (h z hz).2.1)).hasStrictFDerivAt' hd (by simp)
  rw [← weightedLinearEquiv_eq q hq0] at hstrict
  let e₀ := hstrict.toPartialHomeomorph (weightedMap q)
  have hsrc : (0:P)∈e₀.source := hstrict.mem_toPartialHomeomorph_source
  have hcoe : (e₀:P→P)=weightedMap q := hstrict.toPartialHomeomorph_coe
  let U := cuspPlaneOpen ∩ cuspDefect ⁻¹' Metric.ball (0:ℂ) r
  have hU : IsOpen U := cuspPlaneOpen_open.inter (isOpen_ball.preimage defect_contdiff.continuous)
  have hU0 : (0:P)∈U := ⟨cuspPlaneOpen_zero,by simpa [cuspDefect] using (Metric.mem_ball_self hr : (0:ℂ)∈Metric.ball 0 r)⟩
  let e := e₀.restr U
  have heS : e.source=e₀.source∩U := e₀.restr_source' U hU
  have he0 : (0:P)∈e.source := heS.symm ▸ ⟨hsrc,hU0⟩
  have hce : (e:P→P)=weightedMap q := hcoe
  have ht0 : (0:P)∈e.target := by
    have ht := e.map_source he0
    rw [hce,weightedMap_zero] at ht
    exact ht
  refine ⟨q,e,he0,ht0,hce,?_ ,?_⟩
  · intro p hp
    rw [heS] at hp; exact hp.2.1
  · intro p hp
    rw [heS] at hp
    obtain ⟨hn,hd,he⟩ := h (cuspDefect p) hp.2.2
    refine ⟨weightedMap_deriv q p hd,?_ ,?_⟩
    · rw [hce]; exact weightedMap_cusp q p hn
    · intro u v
      rw [weightedMap_wedge,he,scalarResidue_eq]

#print axioms weightedLinearEquiv_eq
#print axioms actual_darboux_homeo
end ThomasYauCuspChart
