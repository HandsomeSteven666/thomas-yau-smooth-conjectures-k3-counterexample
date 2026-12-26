import AnnulusSmoothPatch
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
open scoped Topology ContDiff
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def cutoffPotential (f chi : ℂ→ℝ) (w : ℂ) : ℝ :=
  (((2:ℂ)/5)*w^5).re+chi w*f w

theorem cutoffPotential_form {f chi : ℂ→ℝ} (w : ℂ) (hw : w≠0)
    (h : DifferentiableAt ℝ (fun v => chi v*f v) w) (v : ℂ) :
    fderiv ℝ (cutoffPotential f chi) w v=(cutoffY f chi w*(2*w)*v).re := by
  have hp := Complex.reCLM.hasFDerivAt.comp w (cuspPrimitive_deriv w).complexToReal_fderiv
  have hd := hp.add h.hasFDerivAt
  have hdf : HasFDerivAt (cutoffPotential f chi) _ w := hd
  rw [hdf.fderiv]
  change ((2*w^4)*v).re+fderiv ℝ (fun v => chi v*f v) w v=_
  rw [← cutoffY_form f chi w hw v,← Complex.add_re]
  congr 1
  ring

theorem pointwise_lagrangian {f chi : ℂ→ℝ} {S : Set ℂ}
    (hS : IsOpen S) (h0 : ∀ w∈S, w≠0)
    (hf : ContDiffOn ℝ ∞ f S) (hchi : ContDiffOn ℝ ∞ chi S)
    (w : ℂ) (hw : w∈S) (u v : ℂ) :
    ((fderiv ℝ (cutoffY f chi) w u)*(2*w)*v -
      (fderiv ℝ (cutoffY f chi) w v)*(2*w)*u).re=0 := by
  let y := cutoffY f chi
  let F := cutoffPotential f chi
  have hsm := cutoffY_smooth hS h0 hf hchi
  have hy := ((hsm w hw).contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp)
  have hCusp : ContDiff ℝ ∞ (fun z : ℂ => (((2:ℂ)/5)*z^5).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul (contDiff_id.pow 5))
  have hF : ContDiffOn ℝ ∞ F S := hCusp.contDiffOn.add (hchi.mul hf)
  have hFat := (hF w hw).contDiffAt (hS.mem_nhds hw)
  have hSym := hFat.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.mpr (show (2:ENat) ≤ ⊤ from le_top))
  have hFD := ((contDiffOn_infty_iff_fderiv_of_isOpen hS).mp hF).2
  have hFDat := ((hFD w hw).contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp)
  have hEval (q : ℂ) : HasFDerivAt (fun z => fderiv ℝ F z q)
      (((ContinuousLinearMap.apply ℝ ℝ q).comp (fderiv ℝ (fderiv ℝ F) w))) w := by
    exact (ContinuousLinearMap.apply ℝ ℝ q).hasFDerivAt.comp w
      hFDat.hasFDerivAt
  have hPair (p q : ℂ) :
      (fderiv ℝ (fderiv ℝ F) w p) q =
      ((fderiv ℝ y w p)*(2*w)*q+y w*(2*p)*q).re := by
    have he : (fun z => fderiv ℝ F z q) =ᶠ[𝓝 w] fun z => (y z*(2*z)*q).re := by
      filter_upwards [hS.mem_nhds hw] with z hz
      exact cutoffPotential_form z (h0 z hz)
        ((((hchi.mul hf) z hz).contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp)) q
    have hconst : HasFDerivAt (fun _ : ℂ => (2:ℂ)) (0:ℂ→L[ℝ]ℂ) w := hasFDerivAt_const _ _
    have hr := Complex.reCLM.hasFDerivAt.comp w ((hy.hasFDerivAt.mul (hconst.mul (hasFDerivAt_id w))).mul_const q)
    have ht := hr.congr_of_eventuallyEq he
    have hEq := (hEval q).fderiv.symm.trans ht.fderiv
    have hE := congrArg (fun D : ℂ→L[ℝ]ℝ => D p) hEq
    convert hE using 1 <;> simp [y,ContinuousLinearMap.comp_apply,add_mul] <;> ring
  have hS' := hSym.eq u v
  rw [hPair,hPair] at hS'
  rw [show y w*(2*u)*v=y w*(2*v)*u by ring] at hS'
  simp only [Complex.add_re] at hS'
  rw [Complex.sub_re]
  linarith
#print axioms cutoffPotential_form
#print axioms pointwise_lagrangian
end ThomasYauPrimitive
