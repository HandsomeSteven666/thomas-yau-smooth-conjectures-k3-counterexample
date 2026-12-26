import K3GlobalDarbouxField
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def spatialLinearization (V : ℝ × P→P) (p : ℝ × P) : P→L[ℝ]P :=
  (fderiv ℝ V p).comp (ContinuousLinearMap.inr ℝ ℝ P)

def symplCovector (w : P) : P→L[ℝ]ℝ :=
  Complex.reCLM.comp (w.2 • (ContinuousLinearMap.fst ℝ ℂ ℂ)-
    w.1 • (ContinuousLinearMap.snd ℝ ℂ ℂ))

theorem symplCovector_apply (w v : P) :
    symplCovector w v=(wedge v w).re := by
  change (w.2*v.1-w.1*v.2).re=(v.1*w.2-w.1*v.2).re
  rw [mul_comm w.2 v.1]

theorem spatialLinearization_smooth (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (spatialLinearization V) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ V) := contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hV.contDiffOn).2
  exact h.clm_comp contDiff_const

-- Differentiating the actual contraction identity, not merely postulating
-- a Hamiltonian matrix, gives the infinitesimal symplectic identity.
theorem HamiltonianLinearization_symplectic (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (p : ℝ × P) (v w : P) :
    (wedge (spatialLinearization (spatialHamiltonianField H) p v) w).re+
      (wedge v (spatialLinearization (spatialHamiltonianField H) p w)).re=0 := by
  let V := spatialHamiltonianField H
  have hV := spatialHamiltonianField_smooth H hH
  have hD := (hV.differentiable (by simp) p).hasFDerivAt
  have hHH : ContDiff ℝ ∞ (fderiv ℝ H) := contDiffOn_univ.mp ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hH.contDiffOn).2
  have hD2 := (hHH.differentiable (by simp) p).hasFDerivAt
  have he (u : P) :
      (wedge (spatialLinearization V p u) w).re =
        -fderiv ℝ (fderiv ℝ H) p (0,u) (0,w) := by
    have hleft := (symplCovector w).hasFDerivAt.comp p hD
    have hright := (hD2.clm_apply (hasFDerivAt_const (0,w) p)).neg
    have hEq : (fun q=>symplCovector w (V q))=
        (fun q=> -(fderiv ℝ H q) (0,w)) := by
      funext q
      rw [symplCovector_apply]
      exact spatialHamiltonianField_contract H q w
    have hright' : HasFDerivAt (fun q=>symplCovector w (V q))
        (-(fderiv ℝ (fderiv ℝ H) p).flip (0,w)) p := by
      rw [hEq]
      simpa only [ContinuousLinearMap.comp_zero,zero_add] using hright
    have hEq' := congrArg (fun L : (ℝ × P)→L[ℝ]ℝ=>L (0,u))
      (hleft.fderiv.symm.trans hright'.fderiv)
    change symplCovector w (fderiv ℝ V p (0,u))= -fderiv ℝ (fderiv ℝ H) p (0,u) (0,w) at hEq'
    rw [symplCovector_apply] at hEq'
    exact hEq'
  have hf (z : ℝ × P) : HasFDerivAt H (fderiv ℝ H z) z := (hH.differentiable (by simp) z).hasFDerivAt
  have hs := second_derivative_symmetric hf hD2 (0,v) (0,w)
  have hswap : wedge v (spatialLinearization V p w) = -wedge (spatialLinearization V p w) v := by
    simp [wedge]
  have he2 : (wedge (spatialLinearization V p w) v).re =
      -fderiv ℝ (fderiv ℝ H) p (0,w) (0,v) := by
    have hleft := (symplCovector v).hasFDerivAt.comp p hD
    have hright := (hD2.clm_apply (hasFDerivAt_const (0,v) p)).neg
    have hEq : (fun q=>symplCovector v (V q))=
        (fun q=> -(fderiv ℝ H q) (0,v)) := by
      funext q
      rw [symplCovector_apply]
      exact spatialHamiltonianField_contract H q v
    have hright' : HasFDerivAt (fun q=>symplCovector v (V q))
        (-(fderiv ℝ (fderiv ℝ H) p).flip (0,v)) p := by
      rw [hEq]
      simpa only [ContinuousLinearMap.comp_zero,zero_add] using hright
    have hEq' := congrArg (fun L : (ℝ × P)→L[ℝ]ℝ=>L (0,w))
      (hleft.fderiv.symm.trans hright'.fderiv)
    change symplCovector v (fderiv ℝ V p (0,w))= -fderiv ℝ (fderiv ℝ H) p (0,w) (0,v) at hEq'
    rw [symplCovector_apply] at hEq'
    exact hEq'
  change (wedge (spatialLinearization V p v) w).re+(wedge v (spatialLinearization V p w)).re=0
  rw [he v,hswap,Complex.neg_re,he2,hs]
  ring

#print axioms HamiltonianLinearization_symplectic
end ThomasYauPrimitive
