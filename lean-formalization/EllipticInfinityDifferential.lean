import EllipticFiniteDifferential
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def infinityRatio (c s : ℝ) (z : ℂ) : ℂ :=
  (1+(c:ℂ)*(s:ℂ)^2*z^2)*(1+(s:ℂ)^4*z^4)
def infinityDifferential (c s : ℝ) (z : ℂ) : ℂ := -2/root (infinityRatio c s z)

theorem infinityRatio_inv (c s : ℝ) (z : ℂ) (hz : z≠0) :
    annulusRatio c s (1/z)=infinityRatio c s z := by
  unfold annulusRatio infinityRatio
  field_simp [hz]

theorem infinityRatio_positive (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (hss : s^2≤R^2/4) (z : ℂ) (hz : ‖z‖≤1/R) : 0<(infinityRatio c s z).re := by
  by_cases hz0 : z=0
  · simp [infinityRatio,hz0]
  · have hh : 1/z∈outerW R := by
      change R≤‖1/z‖
      rw [norm_div,norm_one,le_div_iff₀ (norm_pos_iff.mpr hz0)]
      nlinarith [(le_div_iff₀ hR).mp hz]
    rw [← infinityRatio_inv c s z hz0]
    exact (outerW_good c s R ⟨hc.1.le,hc.2.le⟩ hR hss _ hh).2

theorem infinity_root_nonzero (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (hss : s^2≤R^2/4) (z : ℂ) (hz : ‖z‖≤1/R) : root (infinityRatio c s z)≠0 := by
  intro h
  have hh := root_sq (infinityRatio c s z)
  rw [h,zero_pow (by norm_num : 2≠0)] at hh
  have hp := infinityRatio_positive c s R hc hR hss z hz
  rw [← hh,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem infinityDifferential_holomorphic (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (hss : s^2≤R^2/4) (z : ℂ) (hz : ‖z‖≤1/R) :
    infinityDifferential c s z≠0 ∧ DifferentiableAt ℂ (infinityDifferential c s) z := by
  have hh := infinity_root_nonzero c s R hc hR hss z hz
  have hp := infinityRatio_positive c s R hc hR hss z hz
  have hd : DifferentiableAt ℂ (infinityRatio c s) z := by unfold infinityRatio; fun_prop
  unfold infinityDifferential root
  exact ⟨div_ne_zero (by norm_num) hh,(differentiableAt_const (-2:ℂ)).div (hd.cpow_const (Or.inl hp)) hh⟩

theorem infinityDifferential_actual (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (hss : s^2≤R^2/4) (z : ℂ) (hz : ‖z‖≤1/R) (hz0 : z≠0) :
    deriv (fun z : ℂ => (1/z)^2) z / annulusY c s (1/z)=infinityDifferential c s z := by
  have hd : HasDerivAt (fun z : ℂ => (1/z)^2) (-2/z^3) z := by
    have hh := ((hasDerivAt_const z (1:ℂ)).div (hasDerivAt_id z) hz0).pow 2
    convert hh using 1
    · simp [id]; field_simp [hz0] <;> ring
  rw [hd.deriv]
  unfold annulusY infinityDifferential
  rw [infinityRatio_inv c s z hz0]
  field_simp [hz0,infinity_root_nonzero c s R hc hR hss z hz]
  <;> ring

theorem infinityDifferential_at_zero (c s : ℝ) : infinityDifferential c s 0= -2 := by
  simp [infinityDifferential,infinityRatio,root]

#print axioms infinityDifferential_holomorphic
#print axioms infinityDifferential_actual
#print axioms infinityDifferential_at_zero
end ThomasYauInner
