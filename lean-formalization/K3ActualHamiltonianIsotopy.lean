import K3FullHamiltonianWitness
import K3ActualGlobalSymplecticFlow
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauResidueTransition
open ThomasYauClosedPaths ThomasYauCuspFiber
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff
local instance : ChartedSpace ThomasYauAtlas.H Model := modelChartedSpace
local instance : IsManifold (𝓘(ℝ,ThomasYauAtlas.H)) ∞ Model := actualModel_real_smooth

theorem globalHamiltonian_compact (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (m₀ : Model)
    (H : ℝ×P→ℝ) (hK : HasCompactSupport H) :
    HasCompactSupport (globalHamiltonianFunction e he m₀ H) := by
  let S : Set (ℝ×Model) := (Prod.fst '' tsupport H) ×ˢ univ
  have hS : IsCompact S := (hK.image continuous_fst).prod isCompact_univ
  apply hS.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hS.isClosed
  intro p hp
  by_cases hm : p.2∈DarbouxDomain e he
  · have hp' : H (p.1,DarbouxChart e he m₀ p.2)≠0 := by
      have h := hp
      change globalHamiltonianFunction e he m₀ H (p.1,p.2)≠0 at h
      rwa [globalHamiltonian_on e he m₀ H _ _ hm] at h
    exact ⟨⟨(p.1,DarbouxChart e he m₀ p.2),subset_closure hp',rfl⟩,trivial⟩
  · exfalso
    apply hp
    simp [globalHamiltonianFunction,hm]

theorem actual_K3_full_moving_fiber_Hamiltonian_isotopy (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
      (r R a b B δ : ℝ),
      ActualRealExact c G ∧ (e:P→P)=weightedMap q ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<B ∧ B<R^2 ∧ 0<δ ∧
      (∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p) ∧
      (∀ p∈e.source, ∀ v w : P, wedge (weightedMapD q p v) (weightedMapD q p w)=residueCoeff k p*wedge v w) ∧
      ∀ (l u : ℝ) (hl : 0<l), l≤u → u<δ →
        ∃ (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
          (hU : tsupport H⊆Prod.snd ⁻¹' e.target),
          (∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0) ∧
          (∀ p∈jointReplacement c r R a b l u hc.1 G,
            H p=replacementPrescription c r R a b l u hc.1 G p) ∧
          (∀ (t s : ℝ) (ht : t∈Ioo l u) (hs : s∈Ioo l u),
            actualK3Flow e he H hH hK hU t s '' globalReplacement e he c t r R a b hc.1 (hl.trans ht.1).ne' G =
              globalReplacement e he c s r R a b hc.1 (hl.trans hs.1).ne' G) ∧
          (∀ t, actualK3Flow e he H hH hK hU t t=Homeomorph.refl Model) ∧
          (∀ t, ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,P)) ∞
             (fun p : ℝ×Model=>actualK3Flow e he H hH hK hU t p.1 p.2)) ∧
          (∀ t s, ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ (actualK3Flow e he H hH hK hU t s : Model→Model) ∧
            ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ ((actualK3Flow e he H hH hK hU t s).symm : Model→Model)) ∧
          (∀ m₀, HasCompactSupport (globalHamiltonianFunction e he m₀ H) ∧
            ContMDiff ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) (𝓘(ℝ,ℝ)) ∞ (globalHamiltonianFunction e he m₀ H)) ∧
          (∀ m₀ p s z a, z∈p.B →
            (packetOmega k p z (packetFlowVelocity e he H hH hK hU p s (p.chart.symm z)) a).re=
              -fderiv ℝ (packetHamiltonian e he m₀ H p s) z a) ∧
          ∀ p r t s z v w, z∈p.B→actualK3Flow e he H hH hK hU t s (p.chart.symm z)∈r.A →
            let F := packetFlowMap e he H hH hK hU p r t s
            (packetOmega k r (F z) (fderiv ℝ F z v) (fderiv ℝ F z w)).re=(packetOmega k p z v w).re := by
  obtain ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hm,hs,ht,hr,hrR,hra,hab,hbB,hBR,hδ,hd,hw,hF⟩ :=
    actual_K3_full_moving_fiber_Hamiltonian_witness k hk
  refine ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hm,hs,ht,hr,hrR,hra,hab,hbB,hBR,hδ,hd,hw,?_⟩
  intro l u hl hlu hu
  obtain ⟨H,hH,hK,hU,hstatic,hpres,hmove⟩ := hF l u hl hlu hu
  refine ⟨H,hH,hK,hU,hstatic,hpres,hmove,actualK3Flow_initial_identity e he H hH hK hU,
    actualK3Flow_joint_ContMDiff e he hs ht H hH hK hU,actualK3Flow_smooth_both e he hs ht H hH hK hU,
    fun m₀=>⟨globalHamiltonian_compact e he m₀ H hK,globalHamiltonian_ContMDiff e he m₀ hs ht H hH hK hU⟩,?_,?_⟩
  · exact fun m₀ p s z a hz=>actual_packet_Hamiltonian_equation k q e he hm hs ht hd hw m₀ H hH hK hU p s z a hz
  · intro p r t s z v w hz hr
    exact actual_packet_flow_preserves_residue k q e he hm hs ht hd hw p.center H hH hK hU p r t s z v w hz hr

#print axioms globalHamiltonian_compact
#print axioms actual_K3_full_moving_fiber_Hamiltonian_isotopy
end ThomasYauPrimitive
