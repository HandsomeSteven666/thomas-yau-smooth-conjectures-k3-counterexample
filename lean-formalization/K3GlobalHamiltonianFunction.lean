import K3DarbouxPacketResidue
import K3SmoothIsotopy
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff
local instance : ChartedSpace ThomasYauAtlas.H Model := modelChartedSpace
local instance : IsManifold (𝓘(ℝ,ThomasYauAtlas.H)) ∞ Model := actualModel_real_smooth
local instance (p : Prop) : Decidable p := Classical.propDecidable p

def globalHamiltonianFunction (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model)
    (H : ℝ×P→ℝ) (p : ℝ×Model) : ℝ :=
    if p.2∈DarbouxDomain e he then H (p.1,DarbouxChart e he m₀ p.2) else 0

theorem globalHamiltonian_on (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model)
    (H : ℝ×P→ℝ) (s : ℝ) (m : Model) (hm : m∈DarbouxDomain e he) :
    globalHamiltonianFunction e he m₀ H (s,m)=H (s,DarbouxChart e he m₀ m) := by
  simp [globalHamiltonianFunction,hm]

theorem globalHamiltonian_off_projected (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model)
    (H : ℝ×P→ℝ) (s : ℝ) (m : Model) (hm : m∉chartImage e he (projectedHamiltonianSupport H)) :
    globalHamiltonianFunction e he m₀ H (s,m)=0 := by
  by_cases hx : m∈DarbouxDomain e he
  · let D := DarbouxChart e he m₀
    have hx' := D.map_source hx
    have hrep : actualDarbouxEmbed e he ⟨D m,hx'⟩=m :=
      (DarbouxChart_inv e he m₀ (D m) hx').symm.trans (D.left_inv hx)
    rw [globalHamiltonian_on e he m₀ H s m hx]
    by_contra hn
    apply hm
    have hmem : D m∈projectedHamiltonianSupport H := ⟨(s,D m),subset_closure hn,rfl⟩
    rw [←hrep]
    exact (chartImage_membership e he _ _).mpr hmem
  · simp [globalHamiltonianFunction,hx]

theorem globalHamiltonian_ContMDiff (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) :
    ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,ℝ)) ∞ (globalHamiltonianFunction e he m₀ H) := by
  let D := DarbouxChart e he m₀
  let A : Set (ℝ×Model) := Prod.snd ⁻¹' D.source
  let K := chartImage e he (projectedHamiltonianSupport H)
  have hKc : IsClosed K := (chartImage_compact e he (projectedHamiltonianSupport_compact H hK)
    (projectedHamiltonianSupport_sub H e.target hU)).isClosed
  have hKsub : K⊆D.source := chartImage_subset_range e he _
  have hD := actualDarboux_real_maximal e he m₀ hs ht
  have hDa : ContMDiffOn (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ D D.source := contMDiffOn_of_mem_maximalAtlas hD
  have hsnd : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,P)) ∞ (@Prod.snd ℝ Model) := contMDiff_snd
  have hfst : ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,ℝ)) ∞ (@Prod.fst ℝ Model) := contMDiff_fst
  have hpair := hfst.contMDiffOn.prodMk_space (hDa.comp hsnd.contMDiffOn (fun x hx=>hx) (s:=A))
  have hC := hH.contMDiff.comp_contMDiffOn hpair
  intro p
  by_cases hp : p∈A
  · have heq : EqOn (globalHamiltonianFunction e he m₀ H) (fun x=>H (x.1,D x.2)) A :=
      fun x hx=>globalHamiltonian_on e he m₀ H x.1 x.2 hx
    exact (hC.congr heq).contMDiffAt ((D.open_source.preimage continuous_snd).mem_nhds hp)
  · have hn : p.2∉K := fun h=>hp (hKsub h)
    have heq : globalHamiltonianFunction e he m₀ H =ᶠ[𝓝 p] (fun _=>0) := by
      filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds hn] with x hx
      exact globalHamiltonian_off_projected e he m₀ H x.1 x.2 hx
    exact contMDiffAt_const.congr_of_eventuallyEq heq

#print axioms globalHamiltonian_off_projected
#print axioms globalHamiltonian_ContMDiff
end ThomasYauPrimitive
