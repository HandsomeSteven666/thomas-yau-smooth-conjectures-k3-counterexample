import K3ResiduePacketClosed
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauResidueTransition

theorem graph_derivative_tangent (x u : P) (hx : x∈cuspDomain) :
    dW (graphAmbient x) (fderiv ℂ graphAmbient x u)=0 := by
  have hg := (graph_smooth.contDiffAt (cuspDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have h := (derivativeW (graphAmbient x)).comp x hg.hasFDerivAt
  have he : fW∘graphAmbient =ᶠ[𝓝 x] (fun _=>0) :=
    Filter.Eventually.of_forall (fun y=>(cuspGraph y).property)
  have hzero := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0:ℂ) x)
  exact congrArg (fun L : P→L[ℂ]ℂ=>L u) hzero

theorem graph_derivative_snd (x u : P) (hx : x∈cuspDomain) :
    (fderiv ℂ graphAmbient x u).2=u := by
  have hg := (graph_smooth.contDiffAt (cuspDomain_open.mem_nhds hx)).differentiableAt (by simp)
  have h := (ContinuousLinearMap.snd ℂ ℂ P).hasFDerivAt.comp x hg.hasFDerivAt
  have hid := h.unique (hasFDerivAt_id x)
  exact congrArg (fun L : P→L[ℂ]P=>L u) hid

theorem actual_graph_residue_coeff (k : ℂ) (x u v : P) (hx : x∈cuspDomain) :
    omega k .W (graphAmbient x) (fderiv ℂ graphAmbient x u) (fderiv ℂ graphAmbient x v)=
      residueCoeff k x*wedge u v := by
  let n : E := (-1/(12*(cuspT x)^11),0,0)
  have hn : dW (graphAmbient x) n=1 := by
    simp [dW,T,X,Y,n,graphAmbient]
    field_simp [cuspT_ne_zero x hx]
  have hz : fW (graphAmbient x)=0 := (cuspGraph x).property
  have hv := graph_derivative_tangent x u hx
  have hw := graph_derivative_tangent x v hx
  rw [show omega k .W (graphAmbient x) (fderiv ℂ graphAmbient x u) (fderiv ℂ graphAmbient x v)=
      k*resW (graphAmbient x) (fderiv ℂ graphAmbient x u) (fderiv ℂ graphAmbient x v) from rfl,
    W_represent _ _ _ _ hz hn hv hw]
  have hu := graph_derivative_snd x u hx
  have hv := graph_derivative_snd x v hx
  unfold vol residueCoeff wedge n
  simp only [Prod.fst,Prod.snd,mul_zero,zero_mul,sub_self,sub_zero,add_zero,hu,hv]
  ring

-- The weighted actual Darboux map pulls back the standard complex wedge
-- to the exact atlas residue, for genuine derivative at every source point.
theorem actual_weighted_Darboux_agreement (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hm : (e:P→P)=weightedMap q)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (x u v : P) (hx : x∈e.source) :
    omega k .W (graphAmbient x) (fderiv ℂ graphAmbient x u) (fderiv ℂ graphAmbient x v)=
      wedge (fderiv ℂ e x u) (fderiv ℂ e x v) := by
  rw [actual_graph_residue_coeff k x u v (he hx).1,hm,(hd x hx).fderiv,hw x hx]

#print axioms actual_graph_residue_coeff
#print axioms actual_weighted_Darboux_agreement
end ThomasYauResidueTransition
