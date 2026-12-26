import K3FluxActualGlueHomeo
open scoped Topology
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauPrimitive ThomasYauProjection ThomasYauClosedPaths ThomasYauInner ThomasYauGlue
noncomputable section
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

-- The glued primitive lives on the actual global K3 replacement subset
-- and has the claimed pullbacks on the actual inner and cap maps.
theorem globalReplacement_flux_potential (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hbR : b<R^2) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R=>normalizedGraph c s r R a b hc.1 hs G w.val))
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target)
    (hdisc : ∀ w : ℂ, ‖w‖≤R → cuspParam w∈e.target) :
    ∃ F : C(globalReplacement e he c s r R a b hc.1 hs G,ℝ),
      (∀ (p : innerPiece c s R) (x : globalReplacement e he c s r R a b hc.1 hs G),
        x.val=actualInnerMap e he c s r R a b hc hs hG hr hrR hss hab hra hsub hEmb ht p →
        F x=innerGluedFlux c s R a b hc.1 hs G p) ∧
      (∀ (z : Metric.closedBall (0:ℂ) (‖q 0‖/R)) (x : globalReplacement e he c s r R a b hc.1 hs G),
        x.val=smoothCapEmbedding z.val → F x=0) := by
  obtain ⟨H,hi,hcap⟩ := actualCapGlueHomeo_identifies q hq e he hmap hdef c s r R a b hc hs hG
    hr hrR hss hab hra hbR hsub hEmb ht hdisc
  let F₀ := fluxQuotient q c s r R a b hc.1 hs G hr hrR hab hbR hsub
  let F : C(globalReplacement e he c s r R a b hc.1 hs G,ℝ) :=
    ⟨F₀ ∘ H.symm,(fluxQuotient_cont q c s r R a b hc.1 hs hG hr hrR hab hbR hsub).comp H.symm.continuous⟩
  refine ⟨F,?_,?_⟩
  · intro p x hx
    have h : x=H (Quot.mk _ (Sum.inl p)) := Subtype.ext (hx.trans (hi p).symm)
    rw [h]
    change F₀ (H.symm (H (Quot.mk _ (Sum.inl p))))=_
    rw [H.symm_apply_apply]
    rfl
  · intro z x hx
    have h : x=H (Quot.mk _ (Sum.inr z)) := Subtype.ext (hx.trans (hcap z).symm)
    rw [h]
    change F₀ (H.symm (H (Quot.mk _ (Sum.inr z))))=_
    rw [H.symm_apply_apply]
    rfl

theorem replacementHomeo_on_inner (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R=>normalizedGraph c s r R a b hc.1 hs G w.val))
    (p : innerPiece c s R) (hp : p.val∈innerPiece c s r) :
    (actualReplacementHomeo c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb p).val=p.val := by
  unfold actualReplacementHomeo
  change (gluedMap (innerPiece c s r) (scaledAnnulus c s r R) _
    (annulusChangeHomeo c s r R a b hc.1 hs G hsub hEmb) _).val=_
  exact gluedMap_on_A _ _ _ _ _ hp

theorem globalFlux_potential_local_values (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hbR : b<R^2) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R=>normalizedGraph c s r R a b hc.1 hs G w.val))
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target)
    (hdisc : ∀ w : ℂ, ‖w‖≤R → cuspParam w∈e.target) :
    ∃ F : C(globalReplacement e he c s r R a b hc.1 hs G,ℝ),
      (∀ (p : innerPiece c s R) (hp : p.val∈innerPiece c s r)
          (x : globalReplacement e he c s r R a b hc.1 hs G),
        x.val=actualDarbouxEmbed e he ⟨p.val,ht (Or.inl hp)⟩ →
        F x=scaleFluxPotential s G (unscaleActual c s hs (innerAsScaled c s R p))-
          annulusFluxAt c s hc.1 hs G (R:ℂ)) ∧
      (∀ (w : fixedAnnulus r R) (x : globalReplacement e he c s r R a b hc.1 hs G),
        x.val=actualDarbouxEmbed e he ⟨normalizedGraph c s r R a b hc.1 hs G w.val,ht (Or.inr ⟨w.val,w.property,rfl⟩)⟩ →
        F x=cutoffFluxPotential c s R a b hc.1 hs G w.val) ∧
      (∀ (z : Metric.closedBall (0:ℂ) (‖q 0‖/R)) (x : globalReplacement e he c s r R a b hc.1 hs G),
        x.val=smoothCapEmbedding z.val → F x=0) := by
  obtain ⟨F,hi,hcap⟩ := globalReplacement_flux_potential q hq e he hmap hdef c s r R a b hc hs hG
    hr hrR hss hab hra hbR hsub hEmb ht hdisc
  refine ⟨F,?_,?_,hcap⟩
  · intro p hp x hx
    have heq := replacementHomeo_on_inner c s r R a b hc hs hG hr hrR hss hab hra hsub hEmb p hp
    have hmap' : actualInnerMap e he c s r R a b hc hs hG hr hrR hss hab hra hsub hEmb ht p =
        actualDarbouxEmbed e he ⟨p.val,ht (Or.inl hp)⟩ := by
      unfold actualInnerMap
      exact congrArg (actualDarbouxEmbed e he) (Subtype.ext heq)
    rw [hi p x (hx.trans hmap'.symm)]
    exact innerGluedFlux_inner c s R a b hc.1 hs G hab p (hp.1.trans_lt hra)
  · intro w x hx
    have hp : scaledGraph c s w.val∈innerPiece c s R :=
      (innerAnnulus_union c s r R hr.le hrR.le hsub).symm ▸ Or.inr ⟨w.val,w.property,rfl⟩
    let p : innerPiece c s R := ⟨scaledGraph c s w.val,hp⟩
    have heq := replacementHomeo_on_annulus c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb w hp
    have hmap' : actualInnerMap e he c s r R a b hc hs hG hr hrR hss hab hra hsub hEmb ht p =
        actualDarbouxEmbed e he ⟨normalizedGraph c s r R a b hc.1 hs G w.val,ht (Or.inr ⟨w.val,w.property,rfl⟩)⟩ := by
      unfold actualInnerMap
      exact congrArg (actualDarbouxEmbed e he) (Subtype.ext heq)
    rw [hi p x (hx.trans hmap'.symm)]
    exact innerGluedFlux_on_graph c s R a b hc.1 hs G w.val (hsub w.property).1 hp

#print axioms globalReplacement_flux_potential
#print axioms globalFlux_potential_local_values
end ThomasYauCuspChart
