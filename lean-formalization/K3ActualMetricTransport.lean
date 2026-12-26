import K3ActualMetricWeights
noncomputable section
open scoped ContDiff Topology Manifold BigOperators
open Set Filter Function Topology ThomasYauAtlas ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauDeform

def packetTransition (p q : Packet) : PartialHomeomorph H H := p.chart.symm ≫ₕ q.chart
def packetTransitionD (p q : Packet) (z : H) : H →L[ℂ] H :=
  fderiv ℂ (packetTransition p q) z

theorem packetTransition_source (p q : Packet) (z : H) :
    z∈(packetTransition p q).source ↔ z∈p.B ∧ p.chart.symm z∈q.A := Iff.rfl

theorem packetTransition_point (p q : Packet) (z : H)
    (hz : z∈(packetTransition p q).source) :
    q.chart.symm (packetTransition p q z)=p.chart.symm z :=
  q.chart.left_inv hz.2

theorem packetTransition_comp_derivative (p q r : Packet) (z : H)
    (hq : z∈(packetTransition p q).source)
    (hr : p.chart.symm z∈r.A) (u : H) :
    packetTransitionD q r (packetTransition p q z) (packetTransitionD p q z u) =
      packetTransitionD p r z u := by
  let A := packetTransition p q
  let B := packetTransition q r
  let C := packetTransition p r
  have hA : z∈A.source := hq
  have hB : A z∈B.source := by
    refine ⟨(A.map_source hA).1,?_⟩
    change q.chart.symm (packetTransition p q z)∈r.A
    rw [packetTransition_point p q z hq]
    exact hr
  have hC : z∈C.source := ⟨hq.1,hr⟩
  have hdA : DifferentiableAt ℂ A z :=
    ((p.smooth_overlap q).contDiffAt (A.open_source.mem_nhds hA)).differentiableAt (by simp)
  have hdB : DifferentiableAt ℂ B (A z) :=
    ((q.smooth_overlap r).contDiffAt (B.open_source.mem_nhds hB)).differentiableAt (by simp)
  have hdC : DifferentiableAt ℂ C z :=
    ((p.smooth_overlap r).contDiffAt (C.open_source.mem_nhds hC)).differentiableAt (by simp)
  have he : B ∘ A =ᶠ[𝓝 z] C := by
    filter_upwards [A.open_source.mem_nhds hA] with y hy
    change r.chart (q.chart.symm (packetTransition p q y))=r.chart (p.chart.symm y)
    rw [packetTransition_point p q y hy]
  have hh := ((hdB.hasFDerivAt.comp z hdA.hasFDerivAt).congr_of_eventuallyEq he.symm).unique
    hdC.hasFDerivAt
  exact congrArg (fun L : H→L[ℂ]H=>L u) hh

theorem packetTransitionD_injective (p q : Packet) (z : H)
    (hz : z∈(packetTransition p q).source) :
    Injective (packetTransitionD p q z) := by
  exact LinearMap.injective_iff_surjective.mpr (packet_overlap_derivative_surjective p q z hz)

#print axioms packetTransition_comp_derivative
#print axioms packetTransitionD_injective
end ThomasYauDeform
