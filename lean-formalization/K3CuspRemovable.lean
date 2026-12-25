import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

noncomputable section
open Set Filter Topology
namespace ThomasYauCusp

def normCoord (x y : ℂ → ℂ) (z : ℂ) : ℂ := y z / x z

theorem cusp_factor (x y : ℂ) (h : y^2=x^3) :
    (y/x)^2=x ∧ (y/x)^3=y := by
  by_cases hx : x=0
  · have hy : y=0 := by
      have h0 : y^2=0 := by simpa [hx] using h
      exact pow_eq_zero h0
    simp [hx,hy]
  · have h2 : (y/x)^2=x := by
      rw [div_pow,h]
      field_simp <;> ring
    refine ⟨h2,?_⟩
    calc
      (y/x)^3 = (y/x)^2*(y/x) := by ring
      _ = x*(y/x) := by rw [h2]
      _ = y := by field_simp

theorem normCoord_contAt {x y : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s∈𝓝 c) (hx : x c=0) (hc : ContinuousAt x c)
    (he : ∀ z∈s, (y z)^2=(x z)^3) : ContinuousAt (normCoord x y) c := by
  have hwc : normCoord x y c=0 := by simp [normCoord,hx]
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hε2 : 0<ε^2 := sq_pos_of_pos hε
  obtain ⟨δ,hδ,hd⟩ := Metric.continuousAt_iff.mp hc (ε^2) hε2
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  refine ⟨min δ r,lt_min hδ hr,?_⟩
  intro z hz
  have hzδ : dist z c<δ := lt_of_lt_of_le hz (min_le_left _ _)
  have hzr : z∈s := hsub (Metric.mem_ball.mpr (lt_of_lt_of_le hz (min_le_right _ _)))
  have hnorm : ‖normCoord x y z‖^2=‖x z‖ := by
    rw [← norm_pow]
    exact congrArg norm (cusp_factor _ _ (he z hzr)).1
  have hsmall := hd hzδ
  rw [hx,dist_zero_right] at hsmall
  rw [hwc,dist_zero_right]
  nlinarith [norm_nonneg (normCoord x y z)]

theorem cusp_normalization_differentiable {x y : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s∈𝓝 c) (hx : x c=0)
    (dx : DifferentiableOn ℂ x s) (dy : DifferentiableOn ℂ y s)
    (hn : ∀ z∈s \ {c}, x z≠0)
    (he : ∀ z∈s, (y z)^2=(x z)^3) :
    DifferentiableOn ℂ (normCoord x y) s := by
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff hs).mp
  refine ⟨?_,normCoord_contAt hs hx (dx.differentiableAt hs).continuousAt he⟩
  exact (dy.mono diff_subset).div (dx.mono diff_subset) hn

theorem no_cusp_immersion {x y : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s∈𝓝 c) (hx : x c=0)
    (dx : DifferentiableOn ℂ x s) (dy : DifferentiableOn ℂ y s)
    (hn : ∀ z∈s \ {c}, x z≠0)
    (he : ∀ z∈s, (y z)^2=(x z)^3) :
    HasDerivAt x 0 c ∧ HasDerivAt y 0 c := by
  have hw := (cusp_normalization_differentiable hs hx dx dy hn he).differentiableAt hs
  have hwt : HasDerivAt (normCoord x y) (deriv (normCoord x y) c) c := hw.hasDerivAt
  have hwc : normCoord x y c=0 := by simp [normCoord,hx]
  have h2 : HasDerivAt (fun z => (normCoord x y z)^2) 0 c := by
    simpa [hwc] using hwt.pow 2
  have h3 : HasDerivAt (fun z => (normCoord x y z)^3) 0 c := by
    simpa [hwc] using hwt.pow 3
  constructor
  · apply h2.congr_of_eventuallyEq
    filter_upwards [hs] with z hz
    exact (cusp_factor _ _ (he z hz)).1.symm
  · apply h3.congr_of_eventuallyEq
    filter_upwards [hs] with z hz
    exact (cusp_factor _ _ (he z hz)).2.symm

#print axioms cusp_factor
#print axioms normCoord_contAt
#print axioms cusp_normalization_differentiable
#print axioms no_cusp_immersion
end ThomasYauCusp

namespace ThomasYauCusp
theorem no_cusp_immersion_analytic {x y : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s∈𝓝 c) (hx : x c=0) (ha : AnalyticAt ℂ x c)
    (dx : DifferentiableOn ℂ x s) (dy : DifferentiableOn ℂ y s)
    (he : ∀ z∈s, (y z)^2=(x z)^3) :
    HasDerivAt x 0 c ∧ HasDerivAt y 0 c := by
  rcases ha.eventually_eq_zero_or_eventually_ne_zero with hzero|hne
  · constructor
    · exact (hasDerivAt_const c (0:ℂ)).congr_of_eventuallyEq hzero
    · apply (hasDerivAt_const c (0:ℂ)).congr_of_eventuallyEq
      filter_upwards [hzero,hs] with z hz hz'
      have hh := he z hz'
      rw [hz,zero_pow (by decide : 3≠0)] at hh
      exact pow_eq_zero hh
  · have h' : ∀ᶠ z in 𝓝 c, z≠c → x z≠0 := by
      simpa using (eventually_nhdsWithin_iff.mp hne)
    let U : Set ℂ := s ∩ {z | z≠c → x z≠0}
    have hU : U∈𝓝 c := inter_mem hs h'
    exact no_cusp_immersion hU hx (dx.mono inter_subset_left) (dy.mono inter_subset_left)
      (fun z hz => hz.1.2 hz.2) (fun z hz => he z hz.1)
#print axioms no_cusp_immersion_analytic
end ThomasYauCusp

namespace ThomasYauCusp
theorem cusp_param_zero_fderiv {x y : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s∈𝓝 c) (hx : x c=0) (ha : AnalyticAt ℂ x c)
    (dx : DifferentiableOn ℂ x s) (dy : DifferentiableOn ℂ y s)
    (he : ∀ z∈s, (y z)^2=(x z)^3) :
    HasFDerivAt (fun z => (x z,y z)) (0 : ℂ →L[ℂ] ℂ × ℂ) c := by
  obtain ⟨hx0,hy0⟩ := no_cusp_immersion_analytic hs hx ha dx dy he
  have hzero : ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (0:ℂ) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    simp
  have hx' : HasFDerivAt x (0 : ℂ →L[ℂ] ℂ) c := by simpa [hzero] using hx0.hasFDerivAt
  have hy' : HasFDerivAt y (0 : ℂ →L[ℂ] ℂ) c := by simpa [hzero] using hy0.hasFDerivAt
  simpa using hx'.prodMk hy'

theorem cusp_param_not_immersion {x y : ℂ → ℂ} {s : Set ℂ} {c : ℂ}
    (hs : s∈𝓝 c) (hx : x c=0) (ha : AnalyticAt ℂ x c)
    (dx : DifferentiableOn ℂ x s) (dy : DifferentiableOn ℂ y s)
    (he : ∀ z∈s, (y z)^2=(x z)^3) :
    ¬Function.Injective (fderiv ℂ (fun z => (x z,y z)) c) := by
  rw [(cusp_param_zero_fderiv hs hx ha dx dy he).fderiv]
  intro hinj
  exact zero_ne_one (hinj (show (0 : ℂ × ℂ)=0 from rfl))
#print axioms cusp_param_zero_fderiv
#print axioms cusp_param_not_immersion
end ThomasYauCusp
