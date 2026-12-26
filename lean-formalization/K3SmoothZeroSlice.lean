import K3SmoothIFT
open scoped Topology ContDiff
open Set Filter ContinuousLinearMap Topology
noncomputable section
namespace ThomasYauK3IFT

-- A genuine parametrization of a regular zero slice of the equation in
-- complex two coordinates; both the ambient coordinate map and the
-- parametrization are smooth, including actual mutual inverse identities.
theorem regularZero_smooth_slice (f : E→ℂ) (d : E→L[ℂ]ℂ) (p : E)
    (hp : f p=0) (hf : ContDiff ℂ ∞ f) (hd : HasStrictFDerivAt f d p)
    (hr : LinearMap.range d.toLinearMap=⊤) :
    ∃ (S : Set E) (B : Set (ℂ × ℂ)) (ψ : E→ℂ × ℂ) (ι : ℂ × ℂ→E),
      IsOpen S ∧ p∈S ∧ IsOpen B ∧ (0:ℂ × ℂ)∈B ∧
      ContDiff ℂ ∞ ψ ∧ ContDiffOn ℂ ∞ ι B ∧
      (∀ q∈S, f q=0 → ψ q∈B ∧ ι (ψ q)=q) ∧
      (∀ z∈B, ι z∈S ∧ f (ι z)=0 ∧ ψ (ι z)=z) ∧ ψ p=0 := by
  obtain ⟨e,hep,h0,heq,he,hei⟩ := regularZero_smooth_ambient_chart f d p hp hf hd hr
  let K := kerEquiv d hr
  let ψ : E→ℂ × ℂ := fun q=>K (e q).2
  let ι : ℂ × ℂ→E := fun z=>e.symm (0,K.symm z)
  let B : Set (ℂ × ℂ) := {z | ((0:ℂ),K.symm z)∈e.target}
  have hB : IsOpen B := e.open_target.preimage (continuous_const.prodMk K.symm.continuous)
  have hB0 : (0:ℂ × ℂ)∈B := by
    change ((0:ℂ),K.symm 0)∈e.target
    rw [map_zero,←h0]
    exact e.map_source hep
  have hψ : ContDiff ℂ ∞ ψ := K.contDiff.comp (contDiff_snd.comp he)
  have hι : ContDiffOn ℂ ∞ ι B := hei.comp (contDiff_const.prodMk K.symm.contDiff).contDiffOn (fun _ h=>h)
  refine ⟨e.source,B,ψ,ι,e.open_source,hep,hB,hB0,hψ,hι,?_,?_,?_⟩
  · intro q hq hzero
    have hfirst := (heq q).trans hzero
    have hpair : ((0:ℂ),K.symm (ψ q))=e q := Prod.ext hfirst.symm (K.symm_apply_apply _)
    exact ⟨show ψ q∈B by change ((0:ℂ),K.symm (ψ q))∈e.target; rw [hpair]; exact e.map_source hq,
      show ι (ψ q)=q by unfold ι; rw [hpair,e.left_inv hq]⟩
  · intro z hz
    have hz' : ((0:ℂ),K.symm z)∈e.target := hz
    refine ⟨e.map_target hz',?_,?_⟩
    · unfold ι
      rw [←heq,e.right_inv hz']
    · unfold ψ ι
      rw [e.right_inv hz',K.apply_symm_apply]
  · unfold ψ; rw [h0]; exact map_zero K

theorem W_smooth_zero_slice (p : E) (hp : fW p=0) :
    ∃ (S : Set E) (B : Set (ℂ × ℂ)) (ψ : E→ℂ × ℂ) (ι : ℂ × ℂ→E),
      IsOpen S ∧ p∈S ∧ IsOpen B ∧ (0:ℂ × ℂ)∈B ∧
      ContDiff ℂ ∞ ψ ∧ ContDiffOn ℂ ∞ ι B ∧
      (∀ q∈S, fW q=0 → ψ q∈B ∧ ι (ψ q)=q) ∧
      (∀ z∈B, ι z∈S ∧ fW (ι z)=0 ∧ ψ (ι z)=z) ∧ ψ p=0 :=
  regularZero_smooth_slice fW (dW p) p hp (by unfold fW; fun_prop) (W_strict p) (W_regular p hp)

theorem Y_smooth_zero_slice (p : E) (hp : fY p=0) :
    ∃ (S : Set E) (B : Set (ℂ × ℂ)) (ψ : E→ℂ × ℂ) (ι : ℂ × ℂ→E),
      IsOpen S ∧ p∈S ∧ IsOpen B ∧ (0:ℂ × ℂ)∈B ∧
      ContDiff ℂ ∞ ψ ∧ ContDiffOn ℂ ∞ ι B ∧
      (∀ q∈S, fY q=0 → ψ q∈B ∧ ι (ψ q)=q) ∧
      (∀ z∈B, ι z∈S ∧ fY (ι z)=0 ∧ ψ (ι z)=z) ∧ ψ p=0 :=
  regularZero_smooth_slice fY (dY p) p hp (by unfold fY; fun_prop) (Y_strict p) (Y_regular p hp)

#print axioms W_smooth_zero_slice
#print axioms Y_smooth_zero_slice
end ThomasYauK3IFT
