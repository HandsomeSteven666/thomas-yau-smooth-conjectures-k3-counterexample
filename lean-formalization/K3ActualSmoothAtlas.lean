import K3AtlasPackets
noncomputable section
open scoped ContDiff Manifold
open Set Topology ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
namespace ThomasYauAtlas

theorem Packet.smooth_overlap (p q : Packet) :
    ContDiffOn ℂ ∞ (p.chart.symm ≫ₕ q.chart) (p.chart.symm ≫ₕ q.chart).source := by
  obtain ⟨U,R,hR,h⟩ := all_actual_transitions p.kind q.kind
  let O := (p.chart.symm ≫ₕ q.chart).source
  have hmem (z : H) (hz : z∈O) :
      z∈p.B ∧ p.chart.symm z∈q.A := hz
  have hRmap : MapsTo p.ι O U := by
    intro z hz
    obtain ⟨hzB,hqA⟩ := hmem z hz
    have hpA := p.chart.map_target hzB
    have hcoord := h (p.chart.symm z) (p.A_domain hpA) (q.A_domain hqA)
    rw [← p.chart_inv_coord z hzB]
    exact hcoord.1
  have hι : ContDiffOn ℂ ∞ p.ι O := p.smoothι.mono (fun z hz=>(hmem z hz).1)
  have hd : ContDiffOn ℂ ∞ (q.ψ ∘ R ∘ p.ι) O :=
    q.smoothψ.comp_contDiffOn (hR.comp hι hRmap)
  apply hd.congr
  intro z hz
  obtain ⟨hzB,hqA⟩ := hmem z hz
  have hpA := p.chart.map_target hzB
  have hcoord := h (p.chart.symm z) (p.A_domain hpA) (q.A_domain hqA)
  change q.chart (p.chart.symm z)=q.ψ (R (p.ι z))
  rw [q.chart_val _ hqA,←p.chart_inv_coord z hzB,hcoord.2]

def modelChartedSpace : ChartedSpace H Model where
  atlas := range Packet.chart
  chartAt m := (Classical.choose (packet_cover m)).chart
  mem_chart_source m := by
    have h := (Classical.choose (packet_cover m)).centerA
    rwa [Classical.choose_spec (packet_cover m)] at h
  chart_mem_atlas m := ⟨Classical.choose (packet_cover m),rfl⟩

local instance : ChartedSpace H Model := modelChartedSpace

theorem actualModel_complex_smooth : IsManifold (𝓘(ℂ,H)) ∞ Model := by
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨p,rfl⟩ := he
  obtain ⟨q,rfl⟩ := he'
  simpa using p.smooth_overlap q

#print axioms Packet.smooth_overlap
#print axioms modelChartedSpace
#print axioms actualModel_complex_smooth
end ThomasYauAtlas
