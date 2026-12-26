import K3LocalIFT
import Mathlib.Analysis.Calculus.ContDiff.Operations
open scoped Topology ContDiff
open Set Filter ContinuousLinearMap Topology
noncomputable section
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace ThomasYauK3IFT

-- Actual ambient implicit chart with smooth inverse on an explicit
-- open restriction, obtained from regularity and inverse derivative
-- openness rather than imposing a smooth structure.
theorem regularZero_smooth_ambient_chart (f : E→ℂ) (d : E→L[ℂ]ℂ) (p : E)
    (hp : f p=0) (hf : ContDiff ℂ ∞ f) (hd : HasStrictFDerivAt f d p)
    (hr : LinearMap.range d.toLinearMap=⊤) :
    ∃ e : PartialHomeomorph E (ℂ × LinearMap.ker d.toLinearMap),
      p∈e.source ∧ e p=(0,0) ∧ (∀ q, (e q).1=f q) ∧
      ContDiff ℂ ∞ (e : E→ℂ × LinearMap.ker d.toLinearMap) ∧
      ContDiffOn ℂ ∞ (e.symm : (ℂ × LinearMap.ker d.toLinearMap)→E) e.target := by
  let hker := d.ker_closedComplemented_of_finiteDimensional_range
  let φ := HasStrictFDerivAt.implicitFunctionDataOfComplemented f d hd hr hker
  let e := φ.toPartialHomeomorph
  let A : E ≃L[ℂ] (ℂ × LinearMap.ker d.toLinearMap) := φ.leftDeriv.equivProdOfSurjectiveOfIsCompl φ.rightDeriv φ.left_range φ.right_range φ.isCompl_ker
  have he : ContDiff ℂ ∞ (e : E→ℂ × LinearMap.ker d.toLinearMap) := by
    change ContDiff ℂ ∞ (fun x : E=>(f x,Classical.choose hker (x-p)))
    exact hf.prodMk ((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const))
  have hdp : HasFDerivAt (e : E→ℂ × LinearMap.ker d.toLinearMap) A.toContinuousLinearMap p :=
    φ.hasStrictFDerivAt.hasFDerivAt
  have hD := he.continuous_fderiv (by simp)
  have hnear : {x : E | ∃ L : E ≃L[ℂ] (ℂ × LinearMap.ker d.toLinearMap),
      L.toContinuousLinearMap=fderiv ℂ e x}∈𝓝 p := by
    have hn := A.nhds
    rw [←hdp.fderiv] at hn
    exact hD.continuousAt.preimage_mem_nhds hn
  obtain ⟨S,hS,ho,hpS⟩ := mem_nhds_iff.mp hnear
  let e' := e.restrOpen S ho
  have hps : p∈e'.source := ⟨φ.pt_mem_toPartialHomeomorph_source,hpS⟩
  have hep : e' p=(0,0) := by
    change (f p,Classical.choose hker (p-p))=(0,0)
    simp [hp]
  refine ⟨e',hps,hep,fun q=>rfl,he,?_⟩
  intro y hy
  have hx : e'.symm y∈S := (e'.map_target hy).2
  obtain ⟨L,hL⟩ := hS hx
  have hf' : HasFDerivAt (e' : E→ℂ × LinearMap.ker d.toLinearMap) L.toContinuousLinearMap (e'.symm y) := by
    rw [hL]
    exact (he.differentiable (by simp) (e'.symm y)).hasFDerivAt
  exact (e'.contDiffAt_symm hy hf' he.contDiffAt).contDiffWithinAt

theorem W_smooth_ambient_chart (p : E) (hp : fW p=0) :
    ∃ e : PartialHomeomorph E (ℂ × LinearMap.ker (dW p).toLinearMap),
      p∈e.source ∧ e p=(0,0) ∧ (∀ q, (e q).1=fW q) ∧
      ContDiff ℂ ∞ (e : E→ℂ × LinearMap.ker (dW p).toLinearMap) ∧
      ContDiffOn ℂ ∞ (e.symm : (ℂ × LinearMap.ker (dW p).toLinearMap)→E) e.target :=
  regularZero_smooth_ambient_chart fW (dW p) p hp (by unfold fW; fun_prop) (W_strict p) (W_regular p hp)

theorem Y_smooth_ambient_chart (p : E) (hp : fY p=0) :
    ∃ e : PartialHomeomorph E (ℂ × LinearMap.ker (dY p).toLinearMap),
      p∈e.source ∧ e p=(0,0) ∧ (∀ q, (e q).1=fY q) ∧
      ContDiff ℂ ∞ (e : E→ℂ × LinearMap.ker (dY p).toLinearMap) ∧
      ContDiffOn ℂ ∞ (e.symm : (ℂ × LinearMap.ker (dY p).toLinearMap)→E) e.target :=
  regularZero_smooth_ambient_chart fY (dY p) p hp (by unfold fY; fun_prop) (Y_strict p) (Y_regular p hp)

#print axioms W_smooth_ambient_chart
#print axioms Y_smooth_ambient_chart
end ThomasYauK3IFT
