import AnnulusEmbed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
open scoped Topology ContDiff
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

theorem annulusGood_open (c s : ℝ) : IsOpen (annulusGood c s) := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  have hc := Complex.continuous_re.continuousAt.comp
    (annulusRatio_diff c s w hw.1).continuousAt
  filter_upwards [isOpen_ne.mem_nhds hw.1,hc.tendsto (Ioi_mem_nhds hw.2)] with v hv hr
  exact ⟨hv,hr⟩

theorem annulusY_smooth (c s : ℝ) : ContDiffOn ℝ ∞ (annulusY c s) (annulusGood c s) := by
  have h : DifferentiableOn ℂ (annulusY c s) (annulusGood c s) :=
    fun w hw => (annulusY_diff c s w hw).differentiableWithinAt
  exact (h.contDiffOn (annulusGood_open c s)).restrict_scalars ℝ

def annulusCoeff (c s : ℝ) (w : ℂ) : ℂ := (annulusY c s w-w^3)*(2*w)

theorem annulusCoeff_smooth (c s : ℝ) :
    ContDiffOn ℝ ∞ (annulusCoeff c s) (annulusGood c s) := by
  unfold annulusCoeff
  exact ((annulusY_smooth c s).sub (contDiff_id.pow 3).contDiffOn).mul
    (contDiff_const.mul contDiff_id).contDiffOn

theorem realForm_explicit (a : ℂ) :
    Complex.reCLM.comp (a • (1:ℂ→L[ℝ]ℂ))=a.re • Complex.reCLM-a.im • Complex.imCLM := by
  ext v
  change (a*v).re=a.re*v.re-a.im*v.im
  exact Complex.mul_re _ _

theorem annulusPrimitive_smooth (c s : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (annulusPrimitive c s hc hs G) (annulusGood c s) := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen (annulusGood_open c s)]
  refine ⟨fun w hw => (annulusPrimitive_deriv c s hc hs hG w hw).differentiableAt.differentiableWithinAt,?_⟩
  have h : ContDiffOn ℝ ∞ (fun w => (annulusCoeff c s w).re • Complex.reCLM-
      (annulusCoeff c s w).im • Complex.imCLM) (annulusGood c s) :=
    ((Complex.reCLM.contDiff.comp_contDiffOn (annulusCoeff_smooth c s)).smul contDiffOn_const).sub
      ((Complex.imCLM.contDiff.comp_contDiffOn (annulusCoeff_smooth c s)).smul contDiffOn_const)
  apply h.congr
  intro w hw
  rw [(annulusPrimitive_deriv c s hc hs hG w hw).fderiv,← realForm_explicit]
  rfl

def radialChi (a b : ℝ) (w : ℂ) : ℝ := Real.smoothTransition ((b-Complex.normSq w)/(b-a))

theorem radialChi_smooth (a b : ℝ) : ContDiff ℝ ∞ (radialChi a b) := by
  have hnorm : ContDiff ℝ ∞ (fun w : ℂ => Complex.normSq w) := by
    have hr : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
    have hi : ContDiff ℝ ∞ Complex.im := Complex.imCLM.contDiff
    simpa [Complex.normSq_apply] using (hr.mul hr).add (hi.mul hi)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnorm).div_const _)

theorem radialChi_inner (a b : ℝ) (hab : a<b) (w : ℂ) (hw : Complex.normSq w<a) :
    radialChi a b =ᶠ[𝓝 w] fun _ => 1 := by
  have h := Complex.continuous_normSq.continuousAt.tendsto (Iio_mem_nhds hw)
  filter_upwards [h] with v hv
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (sub_pos.mpr hab)).mpr
  change Complex.normSq v<a at hv
  linarith

theorem radialChi_outer (a b : ℝ) (hab : a<b) (w : ℂ) (hw : b<Complex.normSq w) :
    radialChi a b =ᶠ[𝓝 w] fun _ => 0 := by
  have h := Complex.continuous_normSq.continuousAt.tendsto (Ioi_mem_nhds hw)
  filter_upwards [h] with v hv
  apply Real.smoothTransition.zero_of_nonpos
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hab.le)
  change b<Complex.normSq v at hv
  linarith

#print axioms annulusGood_open
#print axioms annulusPrimitive_smooth
#print axioms radialChi_smooth
#print axioms radialChi_inner
#print axioms radialChi_outer
end ThomasYauPrimitive
