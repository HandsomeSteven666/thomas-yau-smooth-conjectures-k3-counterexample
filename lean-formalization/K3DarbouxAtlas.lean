import K3DarbouxSmooth
import K3ActualSmoothAtlas
noncomputable section
open scoped ContDiff Manifold Topology
open Set Topology Function ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauCuspChart
namespace ThomasYauAtlas
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def DarbouxDomain (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) : Set Model :=
    range (actualDarbouxEmbed e he)

def DarbouxHomeo (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) :
    DarbouxDomain e he ≃ₜ e.target :=
    (actualDarbouxEmbed_open e he).isEmbedding.toHomeomorph.symm

def DarbouxChart (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model) :
    PartialHomeomorph Model P where
  toFun m := if hm : m∈DarbouxDomain e he then (DarbouxHomeo e he ⟨m,hm⟩).val else 0
  invFun z := if hz : z∈e.target then actualDarbouxEmbed e he ⟨z,hz⟩ else m₀
  source := DarbouxDomain e he
  target := e.target
  map_source' := by intro m hm; rw [dif_pos hm]; exact (DarbouxHomeo e he ⟨m,hm⟩).property
  map_target' := by intro z hz; rw [dif_pos hz]; exact ⟨⟨z,hz⟩,rfl⟩
  left_inv' := by
    intro m hm
    rw [dif_pos hm,dif_pos (DarbouxHomeo e he ⟨m,hm⟩).property]
    exact congrArg Subtype.val ((DarbouxHomeo e he).symm_apply_apply ⟨m,hm⟩)
  right_inv' := by
    intro z hz
    rw [dif_pos hz,dif_pos (show actualDarbouxEmbed e he ⟨z,hz⟩∈DarbouxDomain e he from ⟨_,rfl⟩)]
    exact congrArg Subtype.val ((DarbouxHomeo e he).apply_symm_apply ⟨z,hz⟩)
  open_source := (actualDarbouxEmbed_open e he).isOpen_range
  open_target := e.open_target
  continuousOn_toFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (continuous_subtype_val.comp (DarbouxHomeo e he).continuous).congr (fun q=>by simp [Set.restrict])
  continuousOn_invFun := by
    apply continuousOn_iff_continuous_restrict.mpr
    exact (actualDarbouxEmbed_open e he).continuous.congr (fun q=>by simp [Set.restrict])

theorem DarbouxChart_inv (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (z : P) (hz : z∈e.target) :
    (DarbouxChart e he m₀).symm z=actualDarbouxEmbed e he ⟨z,hz⟩ := by
  change (if h : z∈e.target then actualDarbouxEmbed e he ⟨z,h⟩ else m₀)=_
  rw [dif_pos hz]

theorem DarbouxChart_finite (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    {m : Model} (hm : m∈DarbouxDomain e he) : m∈domain .W := by
  obtain ⟨z,rfl⟩ := hm
  exact actualDarbouxEmbed_finite e he z

theorem DarbouxChart_val (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (m : Model) (hm : m∈DarbouxDomain e he) :
    DarbouxChart e he m₀ m=e (coord .W ⟨m,DarbouxChart_finite e he hm⟩).val.2 := by
  obtain ⟨z,rfl⟩ := hm
  have hz := z.property
  have h := (DarbouxChart e he m₀).right_inv hz
  rw [DarbouxChart_inv e he m₀ z.val hz] at h
  rw [h]
  change z.val=e (actualWZeroHomeo (actualWZeroHomeo.symm (cuspGraph (e.symm z.val)))).val.2
  rw [Homeomorph.apply_symm_apply]
  exact (e.right_inv hz).symm

def graphAmbient (p : P) : E := (cuspT p,p)
theorem graph_smooth : ContDiffOn ℂ ∞ graphAmbient cuspDomain := by
  let f : P→ℂ := fun p=>1+p.2^2-p.1^3
  let g : ℂ→ℂ := fun z=>z^((12:ℂ)⁻¹)
  let V : Set ℂ := {z | 0<z.re}
  have hV : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
  have hg : DifferentiableOn ℂ g V := by
    intro z hz
    exact (differentiableAt_id.cpow_const (Or.inl hz)).differentiableWithinAt
  have hf : ContDiff ℂ ∞ f := by unfold f; fun_prop
  have hgf : ContDiffOn ℂ ∞ (g ∘ f) cuspDomain :=
    (hg.contDiffOn hV).comp hf.contDiffOn (fun _ hp=>hp)
  exact hgf.prodMk contDiff_id.contDiffOn

theorem DarbouxChart_inv_coord (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (z : P) (hz : z∈e.target) :
    (coord .W ⟨(DarbouxChart e he m₀).symm z,DarbouxChart_finite e he ((DarbouxChart e he m₀).map_target hz)⟩).val =
      graphAmbient (e.symm z) := by
  have hsub : (⟨(DarbouxChart e he m₀).symm z,DarbouxChart_finite e he ((DarbouxChart e he m₀).map_target hz)⟩ : domain .W) =
      actualWZeroHomeo.symm (cuspGraph (e.symm z)) := Subtype.ext (DarbouxChart_inv e he m₀ z hz)
  rw [hsub]
  change (actualWZeroHomeo (actualWZeroHomeo.symm (cuspGraph (e.symm z)))).val=_
  rw [Homeomorph.apply_symm_apply]
  rfl

theorem Darboux_to_packet (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (q : Packet) (hs : ContDiffOn ℂ ∞ e.symm e.target) :
    ContDiffOn ℂ ∞ ((DarbouxChart e he m₀).symm ≫ₕ q.chart)
      ((DarbouxChart e he m₀).symm ≫ₕ q.chart).source := by
  let D := DarbouxChart e he m₀
  let O := (D.symm ≫ₕ q.chart).source
  obtain ⟨U,R,hR,h⟩ := all_actual_transitions .W q.kind
  have hz (z : P) (h₀ : z∈O) : z∈e.target ∧ D.symm z∈q.A := h₀
  have hg : ContDiffOn ℂ ∞ (graphAmbient ∘ e.symm) O :=
    graph_smooth.comp (hs.mono (fun z h₀=>(hz z h₀).1)) (fun z h₀=>(he (e.map_target (hz z h₀).1)).1)
  have hmap : MapsTo (graphAmbient ∘ e.symm) O U := by
    intro z h₀
    obtain ⟨hz',hq⟩ := hz z h₀
    rw [Function.comp_apply,←DarbouxChart_inv_coord e he m₀ z hz']
    exact (h _ (DarbouxChart_finite e he (D.map_target hz')) (q.A_domain hq)).1
  have hd := q.smoothψ.comp_contDiffOn (hR.comp hg hmap)
  apply hd.congr
  intro z h₀
  obtain ⟨hz',hq⟩ := hz z h₀
  change q.chart (D.symm z)=q.ψ (R (graphAmbient (e.symm z)))
  rw [q.chart_val _ hq,←DarbouxChart_inv_coord e he m₀ z hz']
  rw [(h _ (DarbouxChart_finite e he (D.map_target hz')) (q.A_domain hq)).2]

theorem packet_to_Darboux (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (p : Packet) (hs : ContDiffOn ℂ ∞ e e.source) :
    ContDiffOn ℂ ∞ (p.chart.symm ≫ₕ DarbouxChart e he m₀)
      (p.chart.symm ≫ₕ DarbouxChart e he m₀).source := by
  let D := DarbouxChart e he m₀
  let O := (p.chart.symm ≫ₕ D).source
  obtain ⟨U,R,hR,h⟩ := all_actual_transitions p.kind .W
  have hz (z : P) (h₀ : z∈O) : z∈p.B ∧ p.chart.symm z∈D.source := h₀
  have hmap : MapsTo p.ι O U := by
    intro z h₀
    obtain ⟨hz',hD⟩ := hz z h₀
    rw [←p.chart_inv_coord z hz']
    exact (h _ (p.A_domain (p.chart.map_target hz')) (DarbouxChart_finite e he hD)).1
  have hRι := hR.comp (p.smoothι.mono (fun z h₀=>(hz z h₀).1)) hmap
  have hmap' : MapsTo (fun z=> (R (p.ι z)).2) O e.source := by
    intro z h₀
    obtain ⟨hz',hD⟩ := hz z h₀
    change (R (p.ι z)).2∈e.source
    rw [←p.chart_inv_coord z hz',(h _ (p.A_domain (p.chart.map_target hz')) (DarbouxChart_finite e he hD)).2]
    obtain ⟨w,hw⟩ := (show p.chart.symm z∈DarbouxDomain e he from hD)
    have hm : (coord .W ⟨p.chart.symm z,DarbouxChart_finite e he hD⟩).val.2=e.symm w.val := by
      have h' := DarbouxChart_inv_coord e he m₀ w.val w.property
      have hs' : (⟨(DarbouxChart e he m₀).symm w.val,DarbouxChart_finite e he ((DarbouxChart e he m₀).map_target w.property)⟩ : domain .W) =
          ⟨p.chart.symm z,DarbouxChart_finite e he hD⟩ :=
        Subtype.ext ((DarbouxChart_inv e he m₀ w.val w.property).trans hw)
      rw [hs'] at h'
      exact congrArg Prod.snd h'
    rw [hm]
    exact e.map_target w.property
  have hd := hs.comp (contDiff_snd.comp_contDiffOn hRι) hmap'
  apply hd.congr
  intro z h₀
  obtain ⟨hz',hD⟩ := hz z h₀
  change D (p.chart.symm z)=e (R (p.ι z)).2
  rw [DarbouxChart_val e he m₀ _ hD,←p.chart_inv_coord z hz',(h _ (p.A_domain (p.chart.map_target hz')) (DarbouxChart_finite e he hD)).2]

#print axioms Darboux_to_packet
#print axioms packet_to_Darboux
end ThomasYauAtlas
