import K3ActualLocalFamilyInvariance
import K3FlowHomeomorphism
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem actualFamilyGlobalInvariance (c r R a b l u B : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hr : 0<r) (hrR : r≤R) (hra : r^2<a) (hab : a<b) (hbB : b<B) (hBR : B<R^2)
    (hss : ∀ s∈Icc l u, s^2≤r^2/4)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc.1 G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc.1 G, H p=replacementPrescription c r R a b l u hc.1 G p)
    (hstatic : ∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0)
    (t : ℝ) (ht : t∈Ioo l u) (x : P) (hx : (t,x)∈jointReplacement c r R a b l u hc.1 G) :
    ∀ s∈Ioo l u, (s,globalFieldFlow (spatialHamiltonianField H)
      (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hk) t x s)∈
      jointReplacement c r R a b l u hc.1 G := by
  let V := spatialHamiltonianField H
  let hV := spatialHamiltonianField_smooth H hH
  let hkV := spatialHamiltonianField_compact H hk
  let F := globalFieldFlow V hV hkV t x
  let A := jointReplacement c r R a b l u hc.1 G
  let S := (fun s : ℝ=>(s,F s)) ⁻¹' A
  have hF : Continuous F := continuous_iff_continuousAt.mpr (fun s=>(globalFieldFlow_deriv V hV hkV t x s).continuousAt)
  have hA : IsCompact A := jointReplacement_compact c r R a b l u hc hG hl hr hrR hss hsub
  have hS : IsClosed S := hA.isClosed.preimage (continuous_id.prodMk hF)
  have hO : IsOpen (S∩Ioo l u) := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hloc := actualFamilyLocalInvariance c r R a b l u B hc.1 hG hl hr hrR hra hab hbB hBR hsub hInj
      H hH hk hpres hstatic s hs.2 (F s) hs.1
    have he : ∀ v, globalFieldFlow V hV hkV s (F s) v=F v :=
      fun v=>globalFieldFlow_comp V hV hkV t s v x
    have hS' : S∈𝓝 s := by
      filter_upwards [hloc] with v hv
      change (v,globalFieldFlow V hV hkV s (F s) v)∈A at hv
      rw [he] at hv
      exact hv
    exact inter_mem hS' (isOpen_Ioo.mem_nhds hs.2)
  have hdis : Disjoint (S∩Ioo l u) Sᶜ := disjoint_left.mpr (fun y hy hn=>hn hy.1)
  have hcover : Ioo l u⊆(S∩Ioo l u)∪Sᶜ := by
    intro s hs
    by_cases h : s∈S
    · exact Or.inl ⟨h,hs⟩
    · exact Or.inr h
  have hSt : t∈S := by
    change (t,F t)∈A
    change (t,globalFieldFlow V hV hkV t x t)∈A
    rw [globalFieldFlow_initial]; exact hx
  have hcontains : (Ioo l u ∩ (S∩Ioo l u)).Nonempty := ⟨t,ht,hSt,ht⟩
  have hAll := isPreconnected_Ioo.subset_left_of_subset_union hO hS.isOpen_compl hdis hcover hcontains
  exact fun s hs=>(hAll hs).1

theorem actualFamilyFlow_bijection (c r R a b l u B : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hr : 0<r) (hrR : r≤R) (hra : r^2<a) (hab : a<b) (hbB : b<B) (hBR : B<R^2)
    (hss : ∀ s∈Icc l u, s^2≤r^2/4)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc.1 G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc.1 G, H p=replacementPrescription c r R a b l u hc.1 G p)
    (hstatic : ∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0)
    (t s : ℝ) (ht : t∈Ioo l u) (hs : s∈Ioo l u) :
    (globalFieldFlowHomeo (spatialHamiltonianField H) (spatialHamiltonianField_smooth H hH)
      (spatialHamiltonianField_compact H hk) t s) '' {x : P | (t,x)∈jointReplacement c r R a b l u hc.1 G} =
        {x : P | (s,x)∈jointReplacement c r R a b l u hc.1 G} := by
  let V := spatialHamiltonianField H
  let hV := spatialHamiltonianField_smooth H hH
  let hkV := spatialHamiltonianField_compact H hk
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact actualFamilyGlobalInvariance c r R a b l u B hc hG hl hr hrR hra hab hbB hBR hss hsub hInj
      H hH hk hpres hstatic t ht y hy s hs
  · intro hx
    let y := globalFieldFlow V hV hkV s x t
    refine ⟨y,actualFamilyGlobalInvariance c r R a b l u B hc hG hl hr hrR hra hab hbB hBR hss hsub hInj
      H hH hk hpres hstatic s hs x hx t ht,?_⟩
    exact (globalFieldFlow_comp V hV hkV s t s x).trans (globalFieldFlow_initial V hV hkV s x)

#print axioms actualFamilyGlobalInvariance
#print axioms actualFamilyFlow_bijection
end ThomasYauPrimitive
