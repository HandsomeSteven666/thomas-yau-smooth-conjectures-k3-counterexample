import K3FlowSupport
import K3ActualDarboux
open scoped Topology
open Set Filter Topology
noncomputable section
namespace ThomasYauPrimitive

def patchOpenMap {M : Type*} [TopologicalSpace M] (U : Set M) (h : U ≃ₜ U) (x : M) : M := by
  classical
  exact if hx : x∈U then (h ⟨x,hx⟩).val else x

theorem patchOpenMap_on {M : Type*} [TopologicalSpace M] (U : Set M) (h : U ≃ₜ U) (x : U) :
    patchOpenMap U h x.val=(h x).val := by
  unfold patchOpenMap
  rw [dif_pos x.property]

theorem patchOpenMap_off {M : Type*} [TopologicalSpace M] (U : Set M) (h : U ≃ₜ U) (x : M) (hx : x∉U) :
    patchOpenMap U h x=x := by
  unfold patchOpenMap
  rw [dif_neg hx]

theorem patchOpenMap_fixed {M : Type*} [TopologicalSpace M] (U K : Set M) (h : U ≃ₜ U)
    (hfix : ∀ x : U, x.val∉K→h x=x) (x : M) (hx : x∉K) :
    patchOpenMap U h x=x := by
  by_cases hU : x∈U
  · rw [show patchOpenMap U h x=(h ⟨x,hU⟩).val from patchOpenMap_on U h ⟨x,hU⟩,hfix ⟨x,hU⟩ hx]
  · exact patchOpenMap_off U h x hU

theorem patchOpenMap_continuous {M : Type*} [TopologicalSpace M] (U K : Set M)
    (hU : IsOpen U) (hK : IsClosed K) (hsub : K⊆U) (h : U ≃ₜ U)
    (hfix : ∀ x : U, x.val∉K→h x=x) : Continuous (patchOpenMap U h) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x∈U
  · have hC : ContinuousOn (patchOpenMap U h) U := by
      rw [continuousOn_iff_continuous_restrict]
      have hEq : U.restrict (patchOpenMap U h)=(fun x : U=>(h x).val) := funext (patchOpenMap_on U h)
      rw [hEq]
      exact continuous_subtype_val.comp h.continuous
    exact hC.continuousAt (hU.mem_nhds hx)
  · have hnot : x∉K := fun h=>hx (hsub h)
    have he : patchOpenMap U h =ᶠ[𝓝 x] id := by
      filter_upwards [hK.isOpen_compl.mem_nhds hnot] with y hy
      exact patchOpenMap_fixed U K h hfix y hy
    exact continuousAt_id.congr he.symm

def patchOpenHomeo {M : Type*} [TopologicalSpace M] (U K : Set M)
    (hU : IsOpen U) (hK : IsClosed K) (hsub : K⊆U) (h : U ≃ₜ U)
    (hfix : ∀ x : U, x.val∉K→h x=x) : M ≃ₜ M where
  toFun := patchOpenMap U h
  invFun := patchOpenMap U h.symm
  left_inv x := by
    by_cases hx : x∈U
    · rw [show patchOpenMap U h x=(h ⟨x,hx⟩).val from patchOpenMap_on U h ⟨x,hx⟩,
        patchOpenMap_on U h.symm,h.symm_apply_apply]
    · rw [patchOpenMap_off U h x hx,patchOpenMap_off U h.symm x hx]
  right_inv x := by
    by_cases hx : x∈U
    · rw [show patchOpenMap U h.symm x=(h.symm ⟨x,hx⟩).val from patchOpenMap_on U h.symm ⟨x,hx⟩,
        patchOpenMap_on U h,h.apply_symm_apply]
    · rw [patchOpenMap_off U h.symm x hx,patchOpenMap_off U h x hx]
  continuous_toFun := patchOpenMap_continuous U K hU hK hsub h hfix
  continuous_invFun := patchOpenMap_continuous U K hU hK hsub h.symm (fun x hx=>h.symm_apply_eq.mpr (hfix x hx).symm)

#print axioms patchOpenHomeo
end ThomasYauPrimitive
