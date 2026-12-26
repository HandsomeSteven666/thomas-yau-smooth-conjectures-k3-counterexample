import K3DarbouxAtlas
noncomputable section
open scoped ContDiff Manifold
open Set Topology ThomasYauCompact ThomasYauCuspChart
namespace ThomasYauAtlas
local instance : ChartedSpace H Model := modelChartedSpace

theorem actualModel_real_smooth : IsManifold (𝓘(ℝ,H)) ∞ Model := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := he'
  simpa using (p.smooth_overlap q).restrict_scalars (𝕜:=ℝ)

theorem actualDarboux_complex_maximal (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target) :
    DarbouxChart e he m₀ ∈ (contDiffGroupoid ∞ (𝓘(ℂ,H))).maximalAtlas Model := by
  apply mem_maximalAtlas_iff.mpr
  intro u hu
  obtain ⟨p,rfl⟩ := hu
  have h₁ := Darboux_to_packet e he m₀ p ht
  have h₂ := packet_to_Darboux e he m₀ p hs
  constructor <;> rw [contDiffGroupoid,mem_groupoid_of_pregroupoid,contDiffPregroupoid] <;>
    constructor
  · simpa using h₁
  · simpa [PartialHomeomorph.trans_symm_eq_symm_trans_symm] using h₂
  · simpa using h₂
  · simpa [PartialHomeomorph.trans_symm_eq_symm_trans_symm] using h₁

theorem actualDarboux_real_maximal (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (m₀ : Model) (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target) :
    DarbouxChart e he m₀ ∈ (contDiffGroupoid ∞ (𝓘(ℝ,H))).maximalAtlas Model := by
  apply mem_maximalAtlas_iff.mpr
  intro u hu
  obtain ⟨p,rfl⟩ := hu
  have h₁ := (Darboux_to_packet e he m₀ p ht).restrict_scalars (𝕜:=ℝ)
  have h₂ := (packet_to_Darboux e he m₀ p hs).restrict_scalars (𝕜:=ℝ)
  constructor <;> rw [contDiffGroupoid,mem_groupoid_of_pregroupoid,contDiffPregroupoid] <;>
    constructor
  · simpa using h₁
  · simpa [PartialHomeomorph.trans_symm_eq_symm_trans_symm] using h₂
  · simpa using h₂
  · simpa [PartialHomeomorph.trans_symm_eq_symm_trans_symm] using h₁

theorem actualDarboux_in_both_atlases (k : ℂ) (hk : k≠0) (m₀ : Model) :
    ∃ (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen),
      0∈e.source ∧ 0∈e.target ∧ (e:P→P)=weightedMap q ∧
      DarbouxChart e he m₀ ∈ (contDiffGroupoid ∞ (𝓘(ℂ,H))).maximalAtlas Model ∧
      DarbouxChart e he m₀ ∈ (contDiffGroupoid ∞ (𝓘(ℝ,H))).maximalAtlas Model ∧
      ∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p ∧
        (cuspDefect (e p)=0 ↔ cuspDefect p=0) ∧
        ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
  obtain ⟨q,e,h0,h0',hm,he,hs,ht,hd⟩ := actual_darboux_smooth_homeo k hk
  exact ⟨q,e,he,h0,h0',hm,actualDarboux_complex_maximal e he m₀ hs ht,
    actualDarboux_real_maximal e he m₀ hs ht,hd⟩

#print axioms actualModel_real_smooth
#print axioms actualDarboux_in_both_atlases
end ThomasYauAtlas
