import K3InnerLiftedVelocity
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem innerLiftTransport (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hr : 0<r) (hrR : r≤R) (hra : r^2<a) (haR : a<R^2) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (C : PrimitiveChart c) (useX : Bool) (p : ℝ × ℂ) (hp : p∈innerLiftDomain C a l u useX) :
    fderiv ℝ (innerJointGraph C) p
      (1,innerLiftVelocity C (spatialHamiltonianField H) useX p)=
        spatialHamiltonianField H (p.1,innerJointGraph C p) := by
  have hs : p.1≠0 := (hl.trans hp.1.1).ne'
  have hsc : (p.1:ℂ)≠0 := by exact_mod_cast hs
  obtain ⟨v,hv⟩ := wideCoreHamiltonian_normal c r R a b l u hc hG hl hr hrR hra haR hab hsub hInj
    H hH hpres p.1 (Ioo_subset_Icc_self hp.1) hs C ⟨p.2,hp.2.1⟩ hp.2.2.1
  have he : innerLiftVelocity C (spatialHamiltonianField H) useX p=v := by
    cases useX
    · have h := congrArg Prod.snd hv
      change (spatialHamiltonianField H (p.1,innerJointGraph C p)).2-
        (scaleChartVelocity p.1 C p.2).2=(p.1:ℂ)^3*C.dy p.2*v at h
      have hn : (p.1:ℂ)^3*C.dy p.2≠0 := mul_ne_zero (pow_ne_zero 3 hsc) hp.2.2.2
      change ((spatialHamiltonianField H (p.1,innerJointGraph C p)).2-(scaleChartVelocity p.1 C p.2).2)/((p.1:ℂ)^3*C.dy p.2)=v
      rw [h,mul_comm ((p.1:ℂ)^3*C.dy p.2),mul_div_cancel_right₀ _ hn]
    · have h := congrArg Prod.fst hv
      change (spatialHamiltonianField H (p.1,innerJointGraph C p)).1-
        (scaleChartVelocity p.1 C p.2).1=(p.1:ℂ)^2*C.dx p.2*v at h
      have hn : (p.1:ℂ)^2*C.dx p.2≠0 := mul_ne_zero (pow_ne_zero 2 hsc) hp.2.2.2
      change ((spatialHamiltonianField H (p.1,innerJointGraph C p)).1-(scaleChartVelocity p.1 C p.2).1)/((p.1:ℂ)^2*C.dx p.2)=v
      rw [h,mul_comm ((p.1:ℂ)^2*C.dx p.2),mul_div_cancel_right₀ _ hn]
  change fderiv ℝ (innerJointGraph C) (p.1,p.2) (1,innerLiftVelocity C (spatialHamiltonianField H) useX p)=_
  rw [he,innerJointGraph_fderiv c C p.1 ⟨p.2,hp.2.1⟩ v]
  exact (add_comm _ _).trans (eq_add_of_sub_eq hv).symm

theorem actualWideCoreFlow_local (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hr : 0<r) (hrR : r≤R) (hra : r^2<a) (haR : a<R^2) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (C : PrimitiveChart c) (useX : Bool) (t : ℝ) (z : ℂ) (ht : (t,z)∈innerLiftDomain C a l u useX) :
    ∃ f : ℝ→ℂ, f t=z ∧ ∀ᶠ s in 𝓝 t, (s,f s)∈innerLiftDomain C a l u useX ∧
      globalFieldFlow (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
        (spatialHamiltonianField_compact H hk) t (innerJointGraph C (t,z)) s=
          innerJointGraph C (s,f s) :=
  chartLocalInvariance _ (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hk)
    _ _ _ (innerLiftDomain_open C a l u useX)
    ((innerJointGraph_smooth C).mono (fun _ hp=>⟨mem_univ _,hp.2.1⟩))
    (innerLiftVelocity_smooth C _ (spatialHamiltonianField_smooth H hH) a l u hl useX)
    (innerLiftTransport c r R a b l u hc hG hl hr hrR hra haR hab hsub hInj H hH hpres C useX) t z ht

#print axioms actualWideCoreFlow_local
end ThomasYauPrimitive
