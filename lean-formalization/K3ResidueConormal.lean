import K3ResidueActualDerivative
noncomputable section
open scoped ContDiff
open Set Filter Topology ThomasYauK3IFT ThomasYauTransitions ThomasYauAtlas
namespace ThomasYauResidueTransition

theorem conormal_chain (f g a : E→ℂ) (R : E→E) (p v : E)
    (df dg : E→L[ℂ]ℂ) (hR : DifferentiableAt ℂ R p)
    (hf : HasFDerivAt f df p) (hg : HasFDerivAt g dg (R p))
    (ha : DifferentiableAt ℂ a p) (hz : f p=0)
    (he : (g∘R) =ᶠ[𝓝 p] (fun q=>a q*f q)) :
    dg (fderiv ℂ R p v)=a p*df v := by
  have h₁ := hg.comp p hR.hasFDerivAt
  have h₂ := ha.hasFDerivAt.mul hf
  have heq := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  have hh := congrArg (fun L : E→L[ℂ]ℂ=>L v) heq
  simpa [hz] using hh

theorem projective_conormal (p v : E) (hp : p.2.2≠0) (hz : fW p=0) :
    dY (wToY p) (fderiv ℂ wToY p v)=p.2.2⁻¹^3*dW p v := by
  have ha := ((Y.differentiable (𝕜:=ℂ)).differentiableAt.inv hp).pow 3
  apply conormal_chain fW fY (fun q=>q.2.2⁻¹^3) wToY p v
    (dW p) (dY (wToY p)) (projective_derivative p hp).differentiableAt (derivativeW p) (derivativeY _) ha hz
  have hne : {q:E | q.2.2≠0} ∈ 𝓝 p :=
    (isOpen_ne_fun (continuous_snd.comp continuous_snd) continuous_const).mem_nhds hp
  filter_upwards [hne] with q hq
  exact projective_equation_factor q hq

theorem baseW_conormal (p v : E) (hp : p.1≠0) (hz : fW p=0) :
    dW (crossW p) (fderiv ℂ crossW p v)= -p.1⁻¹^12*dW p v := by
  have ha := (((T.differentiable (𝕜:=ℂ)).differentiableAt.inv hp).pow 12).neg
  apply conormal_chain fW fW (fun q=> -q.1⁻¹^12) crossW p v
    (dW p) (dW (crossW p)) (baseW_derivative p hp).differentiableAt (derivativeW p) (derivativeW _) ha hz
  have hne : {q:E | q.1≠0} ∈ 𝓝 p := (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp
  filter_upwards [hne] with q hq
  exact baseW_equation_factor q hq

theorem baseY_conormal (p v : E) (hp : p.1≠0) (hz : fY p=0) :
    dY (crossY p) (fderiv ℂ crossY p v)= -Complex.I*p.1^6*dY p v := by
  have ha : DifferentiableAt ℂ (fun q : E=> -Complex.I*q.1^6) p := ((T.differentiable (𝕜:=ℂ)).differentiableAt.pow 6).const_mul (-Complex.I)
  apply conormal_chain fY fY (fun q=> -Complex.I*q.1^6) crossY p v
    (dY p) (dY (crossY p)) (baseY_derivative p hp).differentiableAt (derivativeY p) (derivativeY _) ha hz
  have hne : {q:E | q.1≠0} ∈ 𝓝 p := (isOpen_ne_fun continuous_fst continuous_const).mem_nhds hp
  filter_upwards [hne] with q hq
  exact baseY_equation_factor q hq

#print axioms projective_conormal
#print axioms baseW_conormal
#print axioms baseY_conormal
end ThomasYauResidueTransition
