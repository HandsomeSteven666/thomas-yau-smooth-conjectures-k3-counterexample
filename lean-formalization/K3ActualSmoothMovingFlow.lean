import K3GenericJointSmooth
import K3ActualMovingSymplectic
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart ThomasYauCompact ThomasYauCuspFiber
noncomputable section
namespace ThomasYauPrimitive
local instance : T2Space Model := actualModel_hausdorff

theorem actualFlow_smooth_joint (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × P=>globalFieldFlow V hV hk t p.2 p.1) := by
  have h := genericFlow_smooth_joint V hV hk t
  have he : (fun p : ℝ × P=>globalBanachFlow V hV hk t p.2 p.1)=
      (fun p : ℝ × P=>globalFieldFlow V hV hk t p.2 p.1) := by
    funext p
    exact congrFun (generic_flow_agrees_actual V hV hk t p.2) p.1
  rwa [he] at h

theorem actualHamiltonianFlow_Cinfty_symplectic (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hK : HasCompactSupport H) (t s : ℝ) :
    let F := globalFieldFlowHomeo (spatialHamiltonianField H)
      (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t s
    ContDiff ℝ ∞ (F:P→P) ∧ ContDiff ℝ ∞ (F.symm:P→P) ∧
      ∀ x v w, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re := by
  have hf (a b : ℝ) : ContDiff ℝ ∞ (fun x=>globalFieldFlow (spatialHamiltonianField H)
      (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) a x b) :=
    (actualFlow_smooth_joint _ (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) a).comp
      (contDiff_const.prodMk contDiff_id)
  exact ⟨hf t s,hf s t,fun x=>(actualHamiltonianFlow_initial_derivative_symplectic H hH hK t s x).2⟩

theorem actual_K3_full_moving_fiber_Cinfty_Darboux_flow (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ)
      (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
      (r R a b B δ : ℝ),
      ActualRealExact c G ∧ (e:P→P)=weightedMap q ∧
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
          (∀ t, ContDiff ℝ ∞ (fun p : ℝ × P=>globalFieldFlow (spatialHamiltonianField H)
            (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t p.2 p.1)) ∧
          ∀ t s,
            let F := globalFieldFlowHomeo (spatialHamiltonianField H)
              (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK) t s
            ContDiff ℝ ∞ (F:P→P) ∧ ContDiff ℝ ∞ (F.symm:P→P) ∧
              ∀ x v w, (wedge (fderiv ℝ F x v) (fderiv ℝ F x w)).re=(wedge v w).re := by
  obtain ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hmap,hr,hrR,hra,hab,hbB,hBR,hδ,hd,hF⟩ :=
    actual_K3_full_moving_fiber_topological_flow k hk
  refine ⟨c,hc,G,q,e,he,r,R,a,b,B,δ,hG,hmap,hr,hrR,hra,hab,hbB,hBR,hδ,hd,?_⟩
  intro l u hl hlu hu
  obtain ⟨H,hH,hK,hU,hstatic,hpres,hmove⟩ := hF l u hl hlu hu
  exact ⟨H,hH,hK,hU,hstatic,hpres,hmove,actualFlow_smooth_joint _
    (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hK),
    actualHamiltonianFlow_Cinfty_symplectic H hH hK⟩

#print axioms actual_K3_full_moving_fiber_Cinfty_Darboux_flow
end ThomasYauPrimitive
