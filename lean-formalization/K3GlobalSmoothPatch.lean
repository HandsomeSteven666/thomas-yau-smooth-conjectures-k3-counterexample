import K3FullSmoothWitness
import K3ActualSmoothMovingFlow
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
open scoped ContDiff Manifold Topology
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber ThomasYauAtlas
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff
local instance : ChartedSpace ThomasYauAtlas.H Model := modelChartedSpace
local instance : IsManifold (𝓘(ℝ,ThomasYauAtlas.H)) ∞ Model := actualModel_real_smooth

theorem actualK3Flow_fixed_off_projected_chart_support (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) (x : Model)
    (hx : x∉chartImage e he (projectedHamiltonianSupport H)) :
    actualK3Flow e he H hH hK hU t s x=x := by
  by_cases h : x∈range (actualDarbouxEmbed e he)
  · obtain ⟨z,rfl⟩ := h
    rw [actualK3Flow_on_chart e he H hH hK hU t s z]
    have hn : z.val∉projectedHamiltonianSupport H := fun h=>hx ((chartImage_membership e he _ z).mpr h)
    congr 1
    exact Subtype.ext (HamiltonianFlow_fixed_off_projectedSupport H hH hK t s z.val hn)
  · exact actualK3Flow_off_chart e he H hH hK hU t s x h

theorem actualK3Flow_joint_ContMDiff (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (heS : ContDiffOn ℂ ∞ e e.source) (heT : ContDiffOn ℂ ∞ e.symm e.target)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t : ℝ) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,P)) ∞
      (fun p : ℝ×Model=>actualK3Flow e he H hH hK hU t p.1 p.2) := by
  let V := spatialHamiltonianField H
  let hV := spatialHamiltonianField_smooth H hH
  let hVK := spatialHamiltonianField_compact H hK
  let F : ℝ×P→P := fun p=>globalFieldFlow V hV hVK t p.2 p.1
  have hF : ContMDiff (𝓘(ℝ,ℝ×P)) (𝓘(ℝ,P)) ∞ F := (actualFlow_smooth_joint V hV hVK t).contMDiff
  intro p
  let D := DarbouxChart e he p.2
  have hD := actualDarboux_real_maximal e he p.2 heS heT
  let A : Set (ℝ×Model) := Prod.snd ⁻¹' D.source
  let K := chartImage e he (projectedHamiltonianSupport H)
  have hKc : IsClosed K := (chartImage_compact e he (projectedHamiltonianSupport_compact H hK)
    (projectedHamiltonianSupport_sub H e.target hU)).isClosed
  have hKsub : K⊆D.source := chartImage_subset_range e he _
  by_cases hp : p∈A
  · have hDa : ContMDiffOn (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ D D.source := contMDiffOn_of_mem_maximalAtlas hD
    have hDs : ContMDiffOn (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ D.symm D.target := contMDiffOn_symm_of_mem_maximalAtlas hD
    have hsnd : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,P)) ∞ (@Prod.snd ℝ Model) := contMDiff_snd
    have hfst : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,ℝ)) ∞ (@Prod.fst ℝ Model) := contMDiff_fst
    have hpair := hfst.contMDiffOn.prodMk_space (hDa.comp hsnd.contMDiffOn (fun x hx=>hx) (s:=A))
    have hmid := hF.comp_contMDiffOn hpair
    have hmt : MapsTo (fun x : ℝ×Model=>F (x.1,D x.2)) A D.target := by
      intro x hx
      exact (HamiltonianFlow_preserves_region H hH hK t x.1 e.target hU (D x.2)).mpr (D.map_source hx)
    have hC := hDs.comp hmid hmt
    have hEq : EqOn (fun x : ℝ×Model=>actualK3Flow e he H hH hK hU t x.1 x.2)
        (fun x=>D.symm (F (x.1,D x.2))) A := by
      intro x hx
      have hx' : x.2∈D.source := hx
      have hz := D.map_source hx'
      have heq := D.left_inv hx'
      have hrep : actualDarbouxEmbed e he ⟨D x.2,hz⟩=x.2 :=
        (DarbouxChart_inv e he p.2 (D x.2) hz).symm.trans heq
      have hflow := actualK3Flow_on_chart e he H hH hK hU t x.1 ⟨D x.2,hz⟩
      rw [hrep] at hflow
      change actualK3Flow e he H hH hK hU t x.1 x.2=D.symm (F (x.1,D x.2))
      rw [hflow]
      exact (DarbouxChart_inv e he p.2 (F (x.1,D x.2)) (hmt hx)).symm
    exact (hC.congr hEq).contMDiffAt ((D.open_source.preimage continuous_snd).mem_nhds hp)
  · have hn : p.2∉K := fun h=>hp (hKsub h)
    have hb : (fun x : ℝ×Model=>actualK3Flow e he H hH hK hU t x.1 x.2) =ᶠ[𝓝 p] Prod.snd := by
      filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds hn] with x hx
      exact actualK3Flow_fixed_off_projected_chart_support e he H hH hK hU t x.1 x.2 hx
    exact contMDiffAt_snd.congr_of_eventuallyEq hb

#print axioms actualK3Flow_fixed_off_projected_chart_support
#print axioms actualK3Flow_joint_ContMDiff
end ThomasYauPrimitive
