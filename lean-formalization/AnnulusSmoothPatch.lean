import AnnulusSmooth
open scoped Topology ContDiff
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

theorem realFormCoeff_smooth {D : ℂ→(ℂ→L[ℝ]ℝ)} {S : Set ℂ}
    (hD : ContDiffOn ℝ ∞ D S) :
    ContDiffOn ℝ ∞ (fun w => realFormCoeff (D w)) S := by
  have h1 := hD.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℂ => (1:ℂ)) S)
  have hi := hD.clm_apply (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℂ => Complex.I) S)
  unfold realFormCoeff
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h1).sub
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn hi).mul contDiffOn_const)

theorem cutoffY_smooth {f chi : ℂ→ℝ} {S : Set ℂ}
    (hS : IsOpen S) (h0 : ∀ w∈S, w≠0)
    (hf : ContDiffOn ℝ ∞ f S) (hchi : ContDiffOn ℝ ∞ chi S) :
    ContDiffOn ℝ ∞ (cutoffY f chi) S := by
  have hD := ((contDiffOn_infty_iff_fderiv_of_isOpen hS).mp (hchi.mul hf)).2
  unfold cutoffY
  have hd : ContDiffOn ℂ ∞ (fun w : ℂ => (2*w)⁻¹) S :=
    (contDiff_const.mul contDiff_id).contDiffOn.inv (fun w hw => mul_ne_zero (by norm_num) (h0 w hw))
  simpa only [div_eq_mul_inv] using (contDiff_id.pow 3).contDiffOn.add
    ((realFormCoeff_smooth hD).mul (hd.restrict_scalars ℝ))

def smoothCutoff (c s a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) : ℂ→ℂ :=
  cutoffY (annulusPrimitive c s hc hs G) (radialChi a b)

theorem smoothCutoff_isSmooth (c s a b : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) :
    ContDiffOn ℝ ∞ (smoothCutoff c s a b hc hs G) (annulusGood c s) :=
  cutoffY_smooth (annulusGood_open c s) (fun _ hw => hw.1) (annulusPrimitive_smooth c s hc hs hG)
    (radialChi_smooth a b).contDiffOn

theorem smoothCutoff_inner (c s a b : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hab : a<b) (w : ℂ) (hw : w∈annulusGood c s)
    (hinner : Complex.normSq w<a) :
    smoothCutoff c s a b hc hs G w=annulusY c s w :=
  cutoffY_inner c s hc hs hG w hw _ (radialChi_inner a b hab w hinner)

theorem smoothCutoff_outer (c s a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (hab : a<b) (w : ℂ) (hw : w∈annulusGood c s) (hout : b<Complex.normSq w) :
    smoothCutoff c s a b hc hs G w = w^3 :=
  cutoffY_outer _ _ w hw.1 (radialChi_outer a b hab w hout)

theorem graph_immersion_at (y : ℂ→ℂ) (w : ℂ) (hw : w≠0)
    (hy : DifferentiableAt ℝ y w) :
    Function.Injective (fderiv ℝ (fun v : ℂ => (v^2,y v)) w) := by
  have hx : HasDerivAt (fun v : ℂ => v^2) (2*w) w := by
    convert (hasDerivAt_id w).pow 2 using 1 <;> simp
  have hd := hx.complexToReal_fderiv.prodMk hy.hasFDerivAt
  rw [hd.fderiv]
  intro u v he
  have h := congrArg Prod.fst he
  change (2*w)*u=(2*w)*v at h
  exact mul_left_cancel₀ (mul_ne_zero (by norm_num) hw) h

theorem smoothCutoffGraph_immersed (c s a b : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) :
    Function.Injective (fderiv ℝ (fun v : ℂ => (v^2,smoothCutoff c s a b hc hs G v)) w) :=
  graph_immersion_at _ w hw.1
    (((smoothCutoff_isSmooth c s a b hc hs hG w hw).contDiffAt
      ((annulusGood_open c s).mem_nhds hw)).differentiableAt (by simp))

#print axioms cutoffY_smooth
#print axioms smoothCutoff_isSmooth
#print axioms smoothCutoff_inner
#print axioms smoothCutoff_outer
#print axioms smoothCutoffGraph_immersed
end ThomasYauPrimitive
