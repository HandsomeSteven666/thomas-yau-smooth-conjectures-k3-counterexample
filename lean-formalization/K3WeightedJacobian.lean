import K3WeightedRoot
open scoped Topology ContDiff
noncomputable section
open Set Metric Filter
namespace ThomasYauCuspChart

abbrev P := ℂ × ℂ
def PX : P→L[ℂ]ℂ := ContinuousLinearMap.fst ℂ ℂ ℂ
def PY : P→L[ℂ]ℂ := ContinuousLinearMap.snd ℂ ℂ ℂ
def defectD (p : P) : P→L[ℂ]ℂ := (2*p.2) • PY-(3*p.1^2) • PX
def weightedMap (q : ℂ→ℂ) (p : P) : P := (p.1*(q (cuspDefect p))^2,p.2*(q (cuspDefect p))^3)
def weightedMapD (q : ℂ→ℂ) (p : P) : P→L[ℂ]P :=
  (((q (cuspDefect p))^2 • PX)+(2*p.1*q (cuspDefect p)*deriv q (cuspDefect p)) • defectD p).prod
    (((q (cuspDefect p))^3 • PY)+(3*p.2*(q (cuspDefect p))^2*deriv q (cuspDefect p)) • defectD p)

theorem defect_deriv (p : P) : HasFDerivAt cuspDefect (defectD p) p := by
  have hy := (hasDerivAt_pow 2 (PY p)).hasFDerivAt.comp p PY.hasFDerivAt
  have hx := (hasDerivAt_pow 3 (PX p)).hasFDerivAt.comp p PX.hasFDerivAt
  have h := hy.sub hx
  have he : defectD p = ((ContinuousLinearMap.smulRight (1 : ℂ→L[ℂ]ℂ) (2*PY p^(2-1))).comp PY) -
        ((ContinuousLinearMap.smulRight (1:ℂ→L[ℂ]ℂ) (3*PX p^(3-1))).comp PX) := by
    apply ContinuousLinearMap.ext; intro v
    simp [defectD,PX,PY]
    ring
  rw [he]
  exact h

theorem weightedMap_deriv (q : ℂ→ℂ) (p : P) (hq : DifferentiableAt ℂ q (cuspDefect p)) :
    HasFDerivAt (weightedMap q) (weightedMapD q p) p := by
  have hf := hq.hasDerivAt.hasFDerivAt.comp p (defect_deriv p)
  have h2 := (hasDerivAt_pow 2 (q (cuspDefect p))).hasFDerivAt.comp p hf
  have h3 := (hasDerivAt_pow 3 (q (cuspDefect p))).hasFDerivAt.comp p hf
  have hx := PX.hasFDerivAt (x:=p)
  have hy := PY.hasFDerivAt (x:=p)
  convert (hx.mul h2).prodMk (hy.mul h3) using 1
  ext v <;> simp [weightedMapD, PX,PY,defectD] <;> ring

theorem weightedMap_defect (q : ℂ→ℂ) (p : P) :
    cuspDefect (weightedMap q p)=cuspDefect p*(q (cuspDefect p))^6 := by
  simp [weightedMap,cuspDefect]
  ring

theorem weightedMap_cusp (q : ℂ→ℂ) (p : P) (hq : q (cuspDefect p)≠0) :
    cuspDefect (weightedMap q p)=0 ↔ cuspDefect p=0 := by
  rw [weightedMap_defect]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hq),
    fun h => by rw [h,zero_mul]⟩

def wedge (u v : P) : ℂ := u.1*v.2-v.1*u.2

theorem weightedMap_wedge (q : ℂ→ℂ) (p u v : P) :
    wedge (weightedMapD q p u) (weightedMapD q p v)=
      ((q (cuspDefect p))^5+6*cuspDefect p*(q (cuspDefect p))^4*deriv q (cuspDefect p))*wedge u v := by
  simp [weightedMapD,defectD,PX,PY,wedge,cuspDefect]
  ring

theorem actual_weighted_darboux_derivative (k : ℂ) (hk : k≠0) :
    ∃ (r : ℝ) (q : ℂ→ℂ), 0<r ∧
      ∀ p : P, cuspDefect p∈Metric.ball 0 r →
        HasFDerivAt (weightedMap q) (weightedMapD q p) p ∧
        (cuspDefect (weightedMap q p)=0 ↔ cuspDefect p=0) ∧
        ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
  obtain ⟨r,g,q,hr,hg0,h⟩ := actual_weighted_fifth_root k hk
  refine ⟨r,q,hr,fun p hp => ?_⟩
  obtain ⟨hn,hd,he⟩ := h (cuspDefect p) hp
  refine ⟨weightedMap_deriv q p hd,weightedMap_cusp q p hn,fun u v => ?_⟩
  rw [weightedMap_wedge,he,scalarResidue_eq]
#print axioms weightedMap_deriv
#print axioms weightedMap_wedge
#print axioms actual_weighted_darboux_derivative
end ThomasYauCuspChart
