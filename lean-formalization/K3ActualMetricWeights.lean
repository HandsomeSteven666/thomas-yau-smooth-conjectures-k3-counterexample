import K3DeformRotatedSymplectic
import K3DarbouxMaximalAtlas
import Mathlib.Geometry.Manifold.PartitionOfUnity
noncomputable section
open scoped ContDiff Topology Manifold BigOperators
open Set Filter Function Topology ThomasYauAtlas ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauDeform
local instance : ChartedSpace H Model := modelChartedSpace
local instance : T2Space Model := actualModel_hausdorff
local instance : IsManifold (𝓘(ℝ,H)) ∞ Model := actualModel_real_smooth

structure ActualMetricWeights where
  s : Finset Packet
  χ : SmoothPartitionOfUnity (↑s : Set Packet) (𝓘(ℝ,H)) Model univ
  subordinate : χ.IsSubordinate (fun i => (i:Packet).A)

theorem actual_metric_weights_exist : Nonempty ActualMetricWeights := by
  classical
  have hcover : (univ : Set Model) ⊆ ⋃ p : Packet, p.A := by
    intro x hx
    obtain ⟨p,hp⟩ := packet_cover x
    exact mem_iUnion.mpr ⟨p,by simpa only [hp] using p.centerA⟩
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover (fun p : Packet=>p.A) (fun p=>p.openA) hcover
  have hsub : (univ : Set Model) ⊆ ⋃ i : (↑s:Set Packet), (i:Packet).A := by
    intro x hx
    obtain ⟨p,hp⟩ := mem_iUnion.mp (hs hx)
    obtain ⟨hps,hpx⟩ := mem_iUnion.mp hp
    exact mem_iUnion.mpr ⟨⟨p,hps⟩,hpx⟩
  obtain ⟨χ,hχ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓘(ℝ,H))
    isClosed_univ (fun i : (↑s:Set Packet)=>(i:Packet).A) (fun i=>(i:Packet).openA) hsub
  exact ⟨⟨s,χ,hχ⟩⟩

def metricWeights : ActualMetricWeights := Classical.choice actual_metric_weights_exist

theorem weight_nonzero_in_packet (w : ActualMetricWeights) (i : (↑w.s:Set Packet))
    (x : Model) (hx : w.χ i x≠0) : x∈(i:Packet).A :=
  w.subordinate i (subset_tsupport _ hx)

theorem weight_pos_exists (w : ActualMetricWeights) (x : Model) :
    ∃ i : (↑w.s:Set Packet), 0 < w.χ i x := w.χ.exists_pos_of_mem (mem_univ x)

theorem finite_weights_sum (w : ActualMetricWeights) (x : Model) :
    ∑ i : (↑w.s:Set Packet), w.χ i x=1 := by
  rw [← finsum_eq_sum_of_fintype]
  exact w.χ.sum_eq_one (mem_univ x)

#print axioms actual_metric_weights_exist
#print axioms finite_weights_sum
end ThomasYauDeform
