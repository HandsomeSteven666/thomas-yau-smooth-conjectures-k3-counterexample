import K3ProjectionBase
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
open Set Filter Topology MeasureTheory
open ThomasYauCompact ThomasYauProjection
namespace ThomasYauVertical

theorem continuous_nonneg_integral_zero {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsOpenPosMeasure] (g : A → ℝ)
    (hc : Continuous g) (hi : Integrable g μ) (hn : ∀ a, 0≤g a)
    (hzero : ∫ a,g a ∂μ=0) : ∀ a, g a=0 := by
  have hae := (integral_eq_zero_iff_of_nonneg hn hi).mp hzero
  have he : g=(fun _ => 0) := Measure.eq_of_ae_eq hae hc continuous_const
  exact fun a => congrFun he a

-- This is the analytic verticality implication from the pullback area density.
-- The equality of its integral to the homological intersection/degree is a
-- separate geometric input; it is NOT asserted here without a formal proof.
theorem projection_vertical_of_zero_area {A : Type*} [TopologicalSpace A]
    [PreconnectedSpace A] [Nonempty A] [MeasurableSpace A]
    (μ : Measure A) [μ.IsOpenPosMeasure] (j : A → Model) (energy : A → ℝ)
    (hec : Continuous energy) (hei : Integrable energy μ)
    (hen : ∀ a, 0≤energy a) (hezero : ∫ a,energy a ∂μ=0)
    (hcharts : ∀ a : A,
      ∃ (e : PartialHomeomorph A ℂ) (k : PartialHomeomorph (OnePoint ℂ) ℂ)
        (S : Set ℂ) (d : ℂ → ℂ) (weight : ℂ → ℝ),
        a∈e.source ∧ IsOpen S ∧ IsPreconnected S ∧ e a∈S ∧ S⊆e.target ∧
        (∀ z∈S, projection (j (e.symm z))∈k.source) ∧
        (∀ z∈S, HasDerivAt (fun w => k (projection (j (e.symm w)))) (d z) z ∧
          energy (e.symm z)=weight z*‖d z‖^2 ∧ 0<weight z)) :
    ∃ b : OnePoint ℂ, ∀ a : A, projection (j a)=b := by
  have hz := continuous_nonneg_integral_zero μ energy hec hei hen hezero
  let f : A → OnePoint ℂ := projection ∘ j
  have hlocal : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro a
    obtain ⟨e,k,S,d,w,ha,hS,hSc,haS,hSt,hKS,hder⟩ := hcharts a
    let g : ℂ → ℂ := fun z => k (projection (j (e.symm z)))
    have hd : DifferentiableOn ℂ g S := fun z hz' => (hder z hz').1.differentiableAt.differentiableWithinAt
    have hd0 : ∀ z∈S, deriv g z=0 := by
      intro z hz'
      obtain ⟨hdz,he,hpos⟩ := hder z hz'
      rw [hz] at he
      have hnorm : ‖d z‖^2=0 := (mul_eq_zero.mp he.symm).resolve_left (ne_of_gt hpos)
      have hz0 : d z=0 := norm_eq_zero.mp (pow_eq_zero hnorm)
      exact hdz.deriv.trans hz0
    have hc : Set.EqOn g (fun _ => g (e a)) S :=
      hS.eqOn_of_deriv_eq hSc hd (differentiableOn_const _)
        (fun z hz' => by rw [hd0 z hz',deriv_const]) haS rfl
    have hmem : ∀ᶠ x in 𝓝 a, e x∈S := (e.continuousAt ha).tendsto (hS.mem_nhds haS)
    filter_upwards [hmem,e.open_source.mem_nhds ha] with x hx hs'
    have hxe := hc hx
    change k (projection (j (e.symm (e x))))=k (projection (j (e.symm (e a)))) at hxe
    rw [e.left_inv hs',e.left_inv ha] at hxe
    have h1 := hKS (e x) hx
    have h2 := hKS (e a) haS
    rw [e.left_inv hs'] at h1
    rw [e.left_inv ha] at h2
    exact k.injOn h1 h2 hxe
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨f a,fun x => hlocal.apply_eq_of_isPreconnected isPreconnected_univ trivial trivial⟩

#print axioms continuous_nonneg_integral_zero
#print axioms projection_vertical_of_zero_area
end ThomasYauVertical
