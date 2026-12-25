import K3BaseSwap
import K3LocalIFT

noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauK3IFT
namespace ThomasYauModelLocal
local instance : T2Space Model := actualModel_hausdorff

abbrev ZeroW := {q : E // fW q=0}
abbrev ZeroY := {q : E // fY q=0}
def wTriple : Affine ≃ₜ ZeroW where
  toFun q := ⟨(q.val.1,q.val.2.1,q.val.2.2.1),by
    unfold fW
    have h := q.property.1
    linear_combination h⟩
  invFun q := ⟨(q.val.1,q.val.2.1,q.val.2.2,0),by
    refine ⟨?_,rfl⟩
    have h := q.property
    unfold fW at h
    linear_combination h⟩
  left_inv q := by
    apply Subtype.ext
    change (q.val.1,q.val.2.1,q.val.2.2.1,0)=q.val
    rw [← q.property.2]
  right_inv q := by
    apply Subtype.ext
    rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def yTriple : YAffine ≃ₜ ZeroY where
  toFun q := ⟨(q.val.1,q.val.2.1,q.val.2.2.1),by
    unfold fY
    have h := q.property.1
    linear_combination h⟩
  invFun q := ⟨(q.val.1,q.val.2.1,q.val.2.2,0),by
    refine ⟨?_,rfl⟩
    have h := q.property
    unfold fY at h
    linear_combination h⟩
  left_inv q := by
    apply Subtype.ext
    change (q.val.1,q.val.2.1,q.val.2.2.1,0)=q.val
    rw [← q.property.2]
  right_inv q := by apply Subtype.ext; rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

def actualWZeroHomeo : finiteAffineDomain ≃ₜ ZeroW := actualAffineHomeo.trans wTriple
def actualYZeroHomeo : finiteYDomain ≃ₜ ZeroY := actualYHomeo.trans yTriple
def actualInfinityWZeroHomeo : infinityAffineDomain ≃ₜ ZeroW := infinityAffineHomeo.trans wTriple
def actualInfinityYZeroHomeo : infinityYDomain ≃ₜ ZeroY := infinityYHomeo.trans yTriple

-- Move IFT slice to an open subset of the equation zero space.
def sliceSubtypeHomeo (f : E → ℂ) (S : Set E) :
    {q : {p : E // f p=0} // q.val∈S} ≃ₜ {q : E // q∈S ∧ f q=0} where
  toFun q := ⟨q.val.val,q.property,q.val.property⟩
  invFun q := ⟨⟨q.val,q.property.2⟩,q.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

def subImageHomeo {M : Type*} [TopologicalSpace M] (D : Set M) (U : Set D) :
    (Subtype.val '' U : Set M) ≃ₜ U where
  toFun m := ⟨⟨m.val,by obtain ⟨q,hq,he⟩ := m.property; rw [← he]; exact q.property⟩,by
    obtain ⟨q,hq,he⟩ := m.property
    have h : (⟨m.val, by rw [← he]; exact q.property⟩ : D)=q := Subtype.ext he.symm
    simpa only [h] using hq⟩
  invFun q := ⟨q.val.val,⟨q.val,q.property,rfl⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; fun_prop

theorem model_chart_from_zeros {f : E → ℂ} (D : Set Model) (hD : IsOpen D)
    (h : D ≃ₜ {q : E // f q=0}) (m : D)
    (d : E →L[ℂ] ℂ) (hr : LinearMap.range d.toLinearMap=⊤)
    (S : Set E) (V : Set (LinearMap.ker d.toLinearMap))
    (hS : IsOpen S) (hm : (h m).val∈S) (hV : IsOpen V)
    (hs : Nonempty ({q : E // q∈S ∧ f q=0} ≃ₜ V)) :
    ∃ (A : Set Model) (B : Set (ℂ × ℂ)), IsOpen A ∧ m.val∈A ∧ IsOpen B ∧ Nonempty (A ≃ₜ B) := by
  let U : Set D := {q | (h q).val∈S}
  let A : Set Model := Subtype.val '' U
  let K := kerEquiv d hr
  let B : Set (ℂ × ℂ) := K.symm ⁻¹' V
  have hU : IsOpen U := hS.preimage (continuous_subtype_val.comp h.continuous)
  have hA : IsOpen A := hD.isOpenEmbedding_subtypeVal.isOpenMap _ hU
  have hB : IsOpen B := hV.preimage K.symm.continuous
  obtain ⟨e⟩ := hs
  let e1 : U ≃ₜ {q : {p : E // f p=0} // q.val∈S} := h.subtype (fun _ => Iff.rfl)
  let e2 : V ≃ₜ B := K.toHomeomorph.subtype (fun q => by simp [B])
  exact ⟨A,B,hA,⟨m,hm,rfl⟩,hB,⟨((((subImageHomeo D U).trans e1).trans (sliceSubtypeHomeo f S)).trans e).trans e2⟩⟩

theorem actualModel_locally_C2 (m : Model) :
    ∃ (A : Set Model) (B : Set (ℂ × ℂ)), IsOpen A ∧ m∈A ∧ IsOpen B ∧ Nonempty (A ≃ₜ B) := by
  have h : m∈(finiteAffineDomain ∪ finiteYDomain) ∪ (infinityAffineDomain ∪ infinityYDomain) := by
    rw [full_four_chart_cover]; trivial
  have wcase (D : Set Model) (hD : IsOpen D) (e : D ≃ₜ ZeroW) (hm : m∈D) :
      ∃ (A : Set Model) (B : Set (ℂ × ℂ)), IsOpen A ∧ m∈A ∧ IsOpen B ∧ Nonempty (A ≃ₜ B) := by
    let q : ZeroW := e ⟨m,hm⟩
    obtain ⟨S,V,hS,hq,hV,hzero,hh⟩ := W_surface_model q.val q.property
    exact model_chart_from_zeros D hD e ⟨m,hm⟩ (dW q.val) (W_regular q.val q.property) S V hS hq hV hh
  have ycase (D : Set Model) (hD : IsOpen D) (e : D ≃ₜ ZeroY) (hm : m∈D) :
      ∃ (A : Set Model) (B : Set (ℂ × ℂ)), IsOpen A ∧ m∈A ∧ IsOpen B ∧ Nonempty (A ≃ₜ B) := by
    let q : ZeroY := e ⟨m,hm⟩
    obtain ⟨S,V,hS,hq,hV,hzero,hh⟩ := Y_surface_model q.val q.property
    exact model_chart_from_zeros D hD e ⟨m,hm⟩ (dY q.val) (Y_regular q.val q.property) S V hS hq hV hh
  rcases h with (h|h)|(h|h)
  · exact wcase _ finiteAffineOpen actualWZeroHomeo h
  · exact ycase _ finiteYOpen actualYZeroHomeo h
  · exact wcase _ infinityAffineOpen actualInfinityWZeroHomeo h
  · exact ycase _ infinityYOpen actualInfinityYZeroHomeo h

#print axioms actualModel_locally_C2
end ThomasYauModelLocal
