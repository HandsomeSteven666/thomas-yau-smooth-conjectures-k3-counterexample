import K3ResidueDarbouxAgreement
noncomputable section
open scoped ContDiff Manifold Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact
namespace ThomasYauResidueTransition

theorem Darboux_inverse_graph_residue (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (z u v : P) (hz : z∈e.target) :
    omega k .W (graphAmbient (e.symm z))
      (fderiv ℂ (graphAmbient∘e.symm) z u) (fderiv ℂ (graphAmbient∘e.symm) z v)=wedge u v := by
  have hx := e.map_target hz
  have hgraph := (graph_smooth.contDiffAt (cuspDomain_open.mem_nhds (he hx).1)).differentiableAt (by simp)
  have hdS := (ht.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  have heD := ((hs.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp))
  have hcomp := (hgraph.hasFDerivAt.comp z hdS.hasFDerivAt).fderiv
  rw [hcomp]
  change omega k .W (graphAmbient (e.symm z))
    (fderiv ℂ graphAmbient (e.symm z) (fderiv ℂ e.symm z u))
    (fderiv ℂ graphAmbient (e.symm z) (fderiv ℂ e.symm z v))=_
  rw [actual_weighted_Darboux_agreement k q e he hm hd hw _ _ _ hx]
  have hconst := (heD.hasFDerivAt.comp z hdS.hasFDerivAt)
  have hEq : ((e:P→P)∘e.symm) =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_target.mem_nhds hz] with x hx'
    exact e.right_inv hx'
  have hder := (hconst.congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id z)
  have hdv (a : P) : fderiv ℂ e (e.symm z) (fderiv ℂ e.symm z a)=a :=
    congrArg (fun L : P→L[ℂ]P=>L a) hder
  rw [hdv u,hdv v]

theorem Darboux_inverse_graph_tangent (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (z u : P) (hz : z∈e.target) :
    dEq .W (graphAmbient (e.symm z)) (fderiv ℂ (graphAmbient∘e.symm) z u)=0 := by
  have hgraph := (graph_smooth.contDiffAt (cuspDomain_open.mem_nhds (he (e.map_target hz)).1)).differentiableAt (by simp)
  have hdS := (ht.contDiffAt (e.open_target.mem_nhds hz)).differentiableAt (by simp)
  rw [(hgraph.hasFDerivAt.comp z hdS.hasFDerivAt).fderiv]
  exact graph_derivative_tangent _ _ (he (e.map_target hz)).1

theorem actual_Darboux_packet_residue (k : ℂ) (q : ℂ→ℂ) (e : PartialHomeomorph P P)
    (he : e.source⊆cuspPlaneOpen) (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (hd : ∀ x∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q x) x)
    (hw : ∀ x∈e.source, ∀ u v, wedge (weightedMapD q x u) (weightedMapD q x v)=residueCoeff k x*wedge u v)
    (m₀ : Model) (p : Packet) (z u v : P) (hz : z∈((DarbouxChart e he m₀).symm ≫ₕ p.chart).source) :
    packetOmega k p (((DarbouxChart e he m₀).symm ≫ₕ p.chart) z)
      (fderiv ℂ ((DarbouxChart e he m₀).symm ≫ₕ p.chart) z u)
      (fderiv ℂ ((DarbouxChart e he m₀).symm ≫ₕ p.chart) z v)=wedge u v := by
  let D := DarbouxChart e he m₀
  let C := D.symm ≫ₕ p.chart
  let F := all_residue_transitions k .W p.kind
  let G := graphAmbient∘e.symm
  have hcoords (x : P) (hx : x∈C.source) :
      G x∈F.U ∧ F.R (G x)=p.ι (C x) := by
    have hz' : x∈e.target := hx.1
    have hD : D.symm x∈DarbouxDomain e he := D.map_target hz'
    have hpa : D.symm x∈p.A := hx.2
    have hh := F.coords (D.symm x) (DarbouxChart_finite e he hD) (p.A_domain hpa)
    rw [DarbouxChart_inv_coord e he m₀ x hz'] at hh
    have hC : C x∈p.B := p.chart.map_source hpa
    have heq : (⟨p.chart.symm (C x),p.A_domain (p.chart.map_target hC)⟩ : domain p.kind)=
      ⟨D.symm x,p.A_domain hpa⟩ := Subtype.ext (p.chart.left_inv hpa)
    refine ⟨hh.1,hh.2.trans ?_⟩
    rw [←heq,p.chart_inv_coord _ hC]
  have hz' : z∈e.target := hz.1
  have hD : D.symm z∈DarbouxDomain e he := D.map_target hz'
  have hpa : D.symm z∈p.A := hz.2
  have hC : C z∈p.B := p.chart.map_source hpa
  have hR := (F.smoothR.contDiffAt (F.openU.mem_nhds (hcoords z hz).1)).differentiableAt (by simp)
  have hg : DifferentiableAt ℂ G z :=
    ((graph_smooth.contDiffAt (cuspDomain_open.mem_nhds (he (e.map_target hz')).1)).differentiableAt (by simp)).comp z
      ((ht.contDiffAt (e.open_target.mem_nhds hz')).differentiableAt (by simp))
  have hc := ((Darboux_to_packet e he m₀ p ht).contDiffAt (C.open_source.mem_nhds hz)).differentiableAt (by simp)
  have hι := (p.smoothι.contDiffAt (p.openB.mem_nhds hC)).differentiableAt (by simp)
  have h₁ := hR.hasFDerivAt.comp z hg.hasFDerivAt
  have h₂ := hι.hasFDerivAt.comp z hc.hasFDerivAt
  have heq : F.R∘G =ᶠ[𝓝 z] p.ι∘C := by
    filter_upwards [C.open_source.mem_nhds hz] with x hx
    exact (hcoords x hx).2
  have hder := (h₁.congr_of_eventuallyEq heq.symm).unique h₂
  have hdu (a : P) : fderiv ℂ F.R (G z) (fderiv ℂ G z a)=fderiv ℂ p.ι (C z) (fderiv ℂ C z a) :=
    congrArg (fun L : P→L[ℂ]E=>L a) hder
  have hW := DarbouxChart_inv_coord e he m₀ z hz'
  have hpι : (coord p.kind ⟨D.symm z,p.A_domain hpa⟩).val=p.ι (C z) := by
    have heq' : (⟨p.chart.symm (C z),p.A_domain (p.chart.map_target hC)⟩ : domain p.kind)=
      ⟨D.symm z,p.A_domain hpa⟩ := Subtype.ext (p.chart.left_inv hpa)
    rw [←heq',p.chart_inv_coord _ hC]
  have htan (a : P) : dEq .W (coord .W ⟨D.symm z,DarbouxChart_finite e he hD⟩).val (fderiv ℂ G z a)=0 := by
    rw [hW]
    exact Darboux_inverse_graph_tangent e he ht z a hz'
  have hh := F.res _ (DarbouxChart_finite e he hD) (p.A_domain hpa) _ _ (htan u) (htan v)
  rw [hW,hpι] at hh
  change omega k p.kind (p.ι (C z)) (fderiv ℂ F.R (G z) (fderiv ℂ G z u)) (fderiv ℂ F.R (G z) (fderiv ℂ G z v))=omega k .W (G z) (fderiv ℂ G z u) (fderiv ℂ G z v) at hh
  rw [hdu u,hdu v] at hh
  exact hh.trans (Darboux_inverse_graph_residue k q e he hm hs ht hd hw z u v hz')

#print axioms Darboux_inverse_graph_residue
#print axioms actual_Darboux_packet_residue
end ThomasYauResidueTransition
