import K3PatchAmbientHomeomorphism
import K3ActualMovingFlow
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

def actualK3Flow (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) : Model ≃ₜ Model := by
  let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hK) t s
  let E := (actualDarbouxEmbed_open e he).isEmbedding.toHomeomorph
  let U := Set.range (actualDarbouxEmbed e he)
  let K := chartImage e he (projectedHamiltonianSupport H)
  let Fs : e.target ≃ₜ e.target := F.subtype (fun x=>(HamiltonianFlow_preserves_region H hH hK t s e.target hU x).symm)
  let m : U ≃ₜ U := E.symm.trans (Fs.trans E)
  have hKc : IsClosed K := (chartImage_compact e he (projectedHamiltonianSupport_compact H hK)
    (projectedHamiltonianSupport_sub H e.target hU)).isClosed
  have hfix (x : U) (hx : x.val∉K) : m x=x := by
    have hx' : (E.symm x).val∉projectedHamiltonianSupport H := by
      intro h
      apply hx
      refine ⟨E.symm x,h,?_⟩
      exact congrArg Subtype.val (E.apply_symm_apply x)
    have heq : Fs (E.symm x)=E.symm x := Subtype.ext
      (HamiltonianFlow_fixed_off_projectedSupport H hH hK t s _ hx')
    change E (Fs (E.symm x))=x
    rw [heq,E.apply_symm_apply]
  exact patchOpenHomeo U K (actualDarbouxEmbed_open e he).isOpen_range hKc
    (chartImage_subset_range e he _) m hfix

theorem actualK3Flow_on_chart (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) (z : e.target) :
    let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s
    actualK3Flow e he H hH hK hU t s (actualDarbouxEmbed e he z)=
      actualDarbouxEmbed e he ⟨F z.val,(HamiltonianFlow_preserves_region H hH hK t s e.target hU z.val).mpr z.property⟩ := by
  dsimp only
  let E := (actualDarbouxEmbed_open e he).isEmbedding.toHomeomorph
  let F := globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
    (spatialHamiltonianField_compact H hK) t s
  let Fs : e.target ≃ₜ e.target := F.subtype (fun x=>(HamiltonianFlow_preserves_region H hH hK t s e.target hU x).symm)
  let U := Set.range (actualDarbouxEmbed e he)
  let m : U ≃ₜ U := E.symm.trans (Fs.trans E)
  change patchOpenMap U m (E z).val=actualDarbouxEmbed e he (Fs z)
  rw [patchOpenMap_on U m (E z)]
  change (E (Fs (E.symm (E z)))).val=_
  rw [E.symm_apply_apply]
  rfl

theorem actualK3Flow_off_chart (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) (x : Model)
    (hx : x∉Set.range (actualDarbouxEmbed e he)) :
    actualK3Flow e he H hH hK hU t s x=x := by
  unfold actualK3Flow
  exact patchOpenMap_off _ _ x hx

#print axioms actualK3Flow
#print axioms actualK3Flow_on_chart
#print axioms actualK3Flow_off_chart
end ThomasYauPrimitive
