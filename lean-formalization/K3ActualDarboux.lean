import K3DarbouxHomeo
import K3ProjectionBridge
open scoped Topology
noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauCuspFiber
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def actualDarbouxEmbed (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (z : e.target) : Model :=
  (actualWZeroHomeo.symm (cuspGraph (e.symm z.val))).val

theorem actualDarbouxEmbed_open (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) :
    IsOpenEmbedding (actualDarbouxEmbed e he) := by
  have hi : IsOpenEmbedding (Set.inclusion he) :=
    IsOpenEmbedding.inclusion he (e.open_source.preimage continuous_subtype_val)
  have h := finiteAffineOpen.isOpenEmbedding_subtypeVal.comp
    (actualWZeroHomeo.symm.isOpenEmbedding.comp
      (cuspActualOpen_open.isOpenEmbedding_subtypeVal.comp
        (cuspLocalHomeo.isOpenEmbedding.comp (hi.comp e.toHomeomorphSourceTarget.symm.isOpenEmbedding))))
  convert h using 1

theorem actualDarbouxEmbed_finite (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (z : e.target) : actualDarbouxEmbed e he z∈finiteAffineDomain :=
  (actualWZeroHomeo.symm (cuspGraph (e.symm z.val))).property

theorem actualDarbouxEmbed_projection (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (z : e.target) :
    ThomasYauK3Projection.projection (actualDarbouxEmbed e he z)=(cuspT (e.symm z.val):OnePoint ℂ) := by
  unfold actualDarbouxEmbed
  rw [ThomasYauK3Projection.projection_W_chart,actualWZeroHomeo.apply_symm_apply]
  rfl

theorem actualDarbouxEmbed_cusp (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0) (z : e.target) :
    actualDarbouxEmbed e he z∈actualCuspFiber 1 ↔ cuspDefect z.val=0 := by
  rw [← ThomasYauK3Projection.actual_fibre]
  change ThomasYauK3Projection.projection (actualDarbouxEmbed e he z)=(1:ℂ) ↔ _
  rw [actualDarbouxEmbed_projection]
  constructor
  · intro h
    have ht : cuspT (e.symm z.val)=1 := OnePoint.coe_injective h
    have hc := (cuspGraph_fibre (e.symm z.val)).mp ht
    have heq := (hdef _ (e.map_target z.property)).mpr (sub_eq_zero.mpr hc)
    rwa [e.right_inv z.property] at heq
  · intro h
    have heq := (hdef _ (e.map_target z.property)).mp (by rwa [e.right_inv z.property])
    have ht := (cuspGraph_fibre _).mpr (sub_eq_zero.mp heq)
    rw [ht]

theorem actual_darboux_chart_to_model (k : ℂ) (hk : k≠0) :
    ∃ (q : ℂ→ℂ) (e : PartialHomeomorph P P)
      (he : e.source⊆cuspPlaneOpen),
      0∈e.source ∧ 0∈e.target ∧ (e:P→P)=weightedMap q ∧
      IsOpenEmbedding (actualDarbouxEmbed e he) ∧
      (∀ z : e.target, actualDarbouxEmbed e he z∈actualCuspFiber 1 ↔ cuspDefect z.val=0) ∧
      ∀ p∈e.source, ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
  obtain ⟨q,e,h0,ht0,hmap,he,hd⟩ := actual_darboux_homeo k hk
  exact ⟨q,e,he,h0,ht0,hmap,actualDarbouxEmbed_open e he,
    actualDarbouxEmbed_cusp e he (fun p hp => (hd p hp).2.1),
    fun p hp => (hd p hp).2.2⟩

#print axioms actualDarbouxEmbed_open
#print axioms actualDarbouxEmbed_cusp
#print axioms actual_darboux_chart_to_model
end ThomasYauCuspChart
