import K3GlobalSmoothPatch
open scoped ContDiff Manifold Topology
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber ThomasYauAtlas
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff
local instance : ChartedSpace ThomasYauAtlas.H Model := modelChartedSpace
local instance : IsManifold (𝓘(ℝ,ThomasYauAtlas.H)) ∞ Model := actualModel_real_smooth

theorem actualK3Flow_swapped_inverse (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) :
    (actualK3Flow e he H hH hK hU t s).symm=actualK3Flow e he H hH hK hU s t := by
  ext x
  apply (actualK3Flow e he H hH hK hU t s).injective
  rw [Homeomorph.apply_symm_apply]
  by_cases hx : x∈range (actualDarbouxEmbed e he)
  · obtain ⟨z,rfl⟩ := hx
    rw [actualK3Flow_on_chart e he H hH hK hU s t z,actualK3Flow_on_chart]
    congr 1
    apply Subtype.ext
    exact ((globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t s).apply_symm_apply z.val).symm
  · rw [actualK3Flow_off_chart e he H hH hK hU s t x hx,
      actualK3Flow_off_chart e he H hH hK hU t s x hx]

theorem actualK3Flow_initial_identity (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t : ℝ) :
    actualK3Flow e he H hH hK hU t t=Homeomorph.refl Model := by
  ext x
  by_cases hx : x∈range (actualDarbouxEmbed e he)
  · obtain ⟨z,rfl⟩ := hx
    rw [actualK3Flow_on_chart e he H hH hK hU t t z]
    change actualDarbouxEmbed e he _=actualDarbouxEmbed e he z
    congr 1
    exact Subtype.ext (globalFieldFlow_initial _ (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hK) t z.val)
  · exact actualK3Flow_off_chart e he H hH hK hU t t x hx

set_option maxHeartbeats 1000000 in
theorem actualK3Flow_smooth_both (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (heS : ContDiffOn ℂ ∞ e e.source) (heT : ContDiffOn ℂ ∞ e.symm e.target)
    (H : ℝ×P→ℝ) (hH : ContDiff ℝ ∞ H) (hK : HasCompactSupport H)
    (hU : tsupport H⊆Prod.snd ⁻¹' e.target) (t s : ℝ) :
    ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ (actualK3Flow e he H hH hK hU t s : Model→Model) ∧
    ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ ((actualK3Flow e he H hH hK hU t s).symm : Model→Model) := by
  have hf (a b : ℝ) : ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ (actualK3Flow e he H hH hK hU a b : Model→Model) := by
    have h₁ : ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,ℝ)) ∞ (fun _ : Model=>b) := contMDiff_const
    have h₂ : ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ (id : Model→Model) := contMDiff_id
    have hpair : ContMDiff (𝓘(ℝ,P)) ((𝓘(ℝ,ℝ)).prod (𝓘(ℝ,P))) ∞ (fun x : Model=>(b,x)) := h₁.prodMk h₂
    have hj := actualK3Flow_joint_ContMDiff e he heS heT H hH hK hU a
    have hc := hj.comp hpair
    exact hc
  exact ⟨hf t s,by rw [actualK3Flow_swapped_inverse]; exact hf s t⟩

theorem actual_K3_full_moving_fiber_smooth_isotopy (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
      (r R a b B δ : ℝ),
      ActualRealExact c G ∧ (e:P→P)=weightedMap q ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<B ∧ B<R^2 ∧ 0<δ ∧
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
          ∀ t s, ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ (actualK3Flow e he H hH hK hU t s : Model→Model) ∧
            ContMDiff (𝓘(ℝ,P)) (𝓘(ℝ,P)) ∞ ((actualK3Flow e he H hH hK hU t s).symm : Model→Model) := by
  obtain ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hmap,heS,heT,hr,hrR,hra,hab,hbB,hBR,hδ,hd,hF⟩ :=
    actual_K3_full_moving_fiber_smooth_witness k hk
  refine ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hmap,heS,heT,hr,hrR,hra,hab,hbB,hBR,hδ,hd,?_⟩
  intro l u hl hlu hu
  obtain ⟨H,hH,hK,hU,hstatic,hpres,hmove⟩ := hF l u hl hlu hu
  exact ⟨H,hH,hK,hU,hstatic,hpres,hmove,actualK3Flow_initial_identity e he H hH hK hU,
    actualK3Flow_joint_ContMDiff e he heS heT H hH hK hU,
    actualK3Flow_smooth_both e he heS heT H hH hK hU⟩

#print axioms actualK3Flow_swapped_inverse
#print axioms actualK3Flow_initial_identity
#print axioms actual_K3_full_moving_fiber_smooth_isotopy
end ThomasYauPrimitive
