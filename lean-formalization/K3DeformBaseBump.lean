import K3ActualHamiltonianIsotopy
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
noncomputable section
open scoped ContDiff Topology
open Set Filter Metric Topology MeasureTheory
namespace ThomasYauDeform

def baseBump : ContDiffBump (0:ℂ) := ⟨1/8,1/4,by norm_num,by norm_num⟩
def rho : ℂ→ℝ := baseBump.normed volume

theorem rho_smooth : ContDiff ℝ ∞ rho := by
  apply ContDiffBump.contDiff_normed

theorem rho_integral : ∫ x, rho x=1 := baseBump.integral_normed (μ:=volume)

theorem rho_tsupport : tsupport rho=closedBall (0:ℂ) (1/4) :=
  baseBump.tsupport_normed_eq (μ:=volume)

theorem rho_zero_of_norm (x : ℂ) (hx : 1/4≤‖x‖) : rho x=0 := by
  by_contra h
  have h' : x∈Function.support rho := h
  rw [show Function.support rho=ball (0:ℂ) (1/4) from baseBump.support_normed_eq (μ:=volume)] at h'
  exact (not_lt_of_ge hx) (by simpa [Metric.mem_ball,dist_eq_norm] using h')

theorem rho_critical_zero (x : ℂ) (hx : x^12=1) : rho x=0 := by
  have hn : ‖x‖^12=1 := by rw [←norm_pow,hx,norm_one]
  have hn' : 1≤‖x‖ := by
    by_contra h
    push_neg at h
    have hh := pow_lt_one₀ (norm_nonneg x) h (by norm_num : (12:ℕ)≠0)
    rw [hn] at hh
    exact (lt_irrefl _) hh
  exact rho_zero_of_norm x (by linarith)

-- Real area form in the actual finite complex coordinate.
def area (u v : ℂ) : ℝ := u.re*v.im-u.im*v.re
theorem area_mul (a u v : ℂ) : area (a*u) (a*v)=Complex.normSq a*area u v := by
  simp [area,Complex.mul_re,Complex.mul_im,Complex.normSq_apply]; ring

-- In the infinity coordinate s, the same real area density is expressed
-- by the genuine inverse coordinate derivative, zero around s=0.
def rhoInv (s : ℂ) : ℝ := rho s⁻¹ * Complex.normSq ((s^2)⁻¹)

theorem rhoInv_zero_near_zero (s : ℂ) (hs : ‖s‖<1) : rhoInv s=0 := by
  by_cases h : s=0
  · simp [rhoInv,h]
  · have hn : 1/4≤‖s⁻¹‖ := by
      rw [norm_inv]
      have hn0 := norm_pos_iff.mpr h
      have hi := (one_le_inv₀ hn0).mpr hs.le
      linarith
    simp [rhoInv,rho_zero_of_norm _ hn]

theorem rhoInv_smooth : ContDiff ℝ ∞ rhoInv := by
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : s=0
  · subst s
    have h : rhoInv =ᶠ[𝓝 (0:ℂ)] (fun _=>0) := by
      filter_upwards [ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ)<1)] with x hx
      exact rhoInv_zero_near_zero x (by simpa [Metric.mem_ball,dist_eq_norm] using hx)
    exact contDiffAt_const.congr_of_eventuallyEq h
  · have hi : ContDiffAt ℝ ∞ (fun z:ℂ=>z⁻¹) s := contDiffAt_inv ℝ hs
    have hn : ContDiff ℝ ∞ Complex.normSq := by
      rw [show Complex.normSq = (fun z:ℂ=>z.re^2+z.im^2) from funext (fun z=>by simp [Complex.normSq_apply,pow_two])]
      exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)
    have hs2 : ContDiffAt ℝ ∞ (fun z:ℂ=>(z^2)⁻¹) s := (contDiffAt_id.pow 2).inv (pow_ne_zero _ hs)
    exact (rho_smooth.contDiffAt.comp s hi).mul (hn.contDiffAt.comp s hs2)

theorem rho_inverse_area (t u v : ℂ) (ht : t≠0) :
    rhoInv t⁻¹ * area (-(t^2)⁻¹*u) (-(t^2)⁻¹*v)=rho t*area u v := by
  rw [area_mul]
  simp [rhoInv,inv_pow,Complex.normSq_neg,←Complex.normSq_mul,ht]
  field_simp [(Complex.normSq_pos.mpr ht).ne']
  ring

#print axioms rho_integral
#print axioms rho_tsupport
#print axioms rho_critical_zero
#print axioms rhoInv_smooth
#print axioms rho_inverse_area
end ThomasYauDeform
