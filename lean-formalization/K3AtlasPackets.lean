import K3AtlasTransitions
import Mathlib.Geometry.Manifold.IsManifold.Basic
noncomputable section
open scoped ContDiff
open Set Topology ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
namespace ThomasYauAtlas
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev H := ℂ × ℂ
structure Packet where
  kind : Kind
  center : Model
  hcenter : center ∈ domain kind
  S : Set E
  B : Set H
  ψ : E → H
  ι : H → E
  openS : IsOpen S
  centerS : (coord kind ⟨center,hcenter⟩).val∈S
  openB : IsOpen B
  B0 : (0:H)∈B
  smoothψ : ContDiff ℂ ∞ ψ
  smoothι : ContDiffOn ℂ ∞ ι B
  forward : ∀ q∈S, equation kind q=0 → ψ q∈B ∧ ι (ψ q)=q
  backward : ∀ z∈B, ι z∈S ∧ equation kind (ι z)=0 ∧ ψ (ι z)=z

theorem packet_cover (m : Model) : ∃ p : Packet, p.center=m := by
  obtain ⟨k,hk⟩ := full_cover m
  let q := coord k ⟨m,hk⟩
  have hs : ∃ (S : Set E) (B : Set H) (ψ : E→H) (ι : H→E),
    IsOpen S ∧ q.val∈S ∧ IsOpen B ∧ (0:H)∈B ∧
      ContDiff ℂ ∞ ψ ∧ ContDiffOn ℂ ∞ ι B ∧
      (∀ x∈S, equation k x=0 → ψ x∈B ∧ ι (ψ x)=x) ∧
      (∀ z∈B, ι z∈S ∧ equation k (ι z)=0 ∧ ψ (ι z)=z) ∧ ψ q.val=0 := by
    cases k
    · exact W_smooth_zero_slice q.val q.property
    · exact Y_smooth_zero_slice q.val q.property
    · exact W_smooth_zero_slice q.val q.property
    · exact Y_smooth_zero_slice q.val q.property
  obtain ⟨S,B,ψ,ι,hS,hq,hB,hB0,hψ,hι,hf,hb,_⟩ := hs
  exact ⟨⟨k,m,hk,S,B,ψ,ι,hS,hq,hB,hB0,hψ,hι,hf,hb⟩,rfl⟩

namespace Packet
def U (p : Packet) : Set (domain p.kind) := {m | (coord p.kind m).val∈p.S}
def A (p : Packet) : Set Model := Subtype.val '' p.U
theorem openU (p : Packet) : IsOpen p.U :=
  p.openS.preimage (continuous_subtype_val.comp (coord p.kind).continuous)
theorem openA (p : Packet) : IsOpen p.A :=
  (domain_open p.kind).isOpenEmbedding_subtypeVal.isOpenMap _ p.openU
theorem centerA (p : Packet) : p.center∈p.A := ⟨⟨p.center,p.hcenter⟩,p.centerS,rfl⟩
theorem A_domain (p : Packet) {m : Model} (hm : m∈p.A) : m∈domain p.kind := by
  obtain ⟨q,_,rfl⟩ := hm
  exact q.property
theorem A_S (p : Packet) {m : Model} (hm : m∈p.A) :
    (coord p.kind ⟨m,p.A_domain hm⟩).val∈p.S := by
  obtain ⟨q,hq,rfl⟩ := hm; exact hq

def zeroSliceHomeo (p : Packet) : {q:E // q∈p.S ∧ equation p.kind q=0} ≃ₜ p.B where
  toFun q := ⟨p.ψ q.val,(p.forward q.val q.property.1 q.property.2).1⟩
  invFun z := ⟨p.ι z.val,(p.backward z.val z.property).1,(p.backward z.val z.property).2.1⟩
  left_inv q := Subtype.ext (p.forward q.val q.property.1 q.property.2).2
  right_inv z := Subtype.ext (p.backward z.val z.property).2.2
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact p.smoothψ.continuous.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_restrict.mp p.smoothι.continuousOn

def homeo (p : Packet) : p.A ≃ₜ p.B :=
  (((subImageHomeo (domain p.kind) p.U).trans
    ((coord p.kind).subtype (fun _ => Iff.rfl))).trans
      (sliceSubtypeHomeo (equation p.kind) p.S)).trans p.zeroSliceHomeo

theorem homeo_val (p : Packet) (m : p.A) :
    (p.homeo m).val=p.ψ (coord p.kind ⟨m.val,p.A_domain m.property⟩).val := rfl

theorem homeo_inv_coord (p : Packet) (z : p.B) :
    (coord p.kind ⟨(p.homeo.symm z).val,p.A_domain (p.homeo.symm z).property⟩).val=p.ι z.val := by
  change (coord p.kind ((coord p.kind).symm ⟨p.ι z.val,_⟩)).val=_
  rw [Homeomorph.apply_symm_apply]

-- Extend the genuine homeomorphism between open subsets by arbitrary
-- outside-domain values, used only in the ambient PartialHomeomorph API.
def chart (p : Packet) : PartialHomeomorph Model H where
  toFun m := if hm : m∈p.A then (p.homeo ⟨m,hm⟩).val else 0
  invFun z := if hz : z∈p.B then (p.homeo.symm ⟨z,hz⟩).val else p.center
  source := p.A
  target := p.B
  map_source' := by intro m hm; simp only [dif_pos hm]; exact (p.homeo ⟨m,hm⟩).property
  map_target' := by intro z hz; simp only [dif_pos hz]; exact (p.homeo.symm ⟨z,hz⟩).property
  left_inv' := by intro m hm; rw [dif_pos hm,dif_pos (p.homeo ⟨m,hm⟩).property]; rw [Homeomorph.symm_apply_apply]
  right_inv' := by intro z hz; rw [dif_pos hz,dif_pos (p.homeo.symm ⟨z,hz⟩).property]; rw [Homeomorph.apply_symm_apply]
  open_source := p.openA
  open_target := p.openB
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp p.homeo.continuous).congr (fun q=>by simp [Set.restrict])
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp p.homeo.symm.continuous).congr (fun q=>by simp [Set.restrict])

theorem chart_val (p : Packet) (m : Model) (hm : m∈p.A) :
    p.chart m=p.ψ (coord p.kind ⟨m,p.A_domain hm⟩).val := by
  change (if h : m∈p.A then (p.homeo ⟨m,h⟩).val else 0)=_
  rw [dif_pos hm]; exact p.homeo_val ⟨m,hm⟩
theorem chart_inv_coord (p : Packet) (z : H) (hz : z∈p.B) :
    (coord p.kind ⟨p.chart.symm z,p.A_domain (p.chart.map_target hz)⟩).val=p.ι z := by
  have he : p.chart.symm z=(p.homeo.symm ⟨z,hz⟩).val := by
    change (if h : z∈p.B then (p.homeo.symm ⟨z,h⟩).val else p.center)=_
    rw [dif_pos hz]
  rw [← p.homeo_inv_coord ⟨z,hz⟩]
  congr 2
  exact Subtype.ext he
end Packet
#print axioms packet_cover
#print axioms Packet.chart
#print axioms Packet.chart_val
#print axioms Packet.chart_inv_coord
end ThomasYauAtlas
