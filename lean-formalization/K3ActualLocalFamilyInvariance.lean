import K3InnerLiftedInvariance
import K3AnnularLiftedInvariance
import K3StationaryHamiltonianFlow
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem scaledPoint_chart (c s : ℝ) (hc : 0<c) (hs : s≠0) (p : Scaled c s) :
    ∃ (C : PrimitiveChart c) (z : C.target), innerJointGraph C (s,z.val)=p.val := by
  let q := unscaleActual c s hs p
  obtain ⟨C,hq,_,_,_,_⟩ := actual_chart_ambient_smooth_cover c hc q
  let z := C.chart ⟨q,hq⟩
  have hz : (C.chart.symm z).val=q := congrArg Subtype.val (C.chart.symm_apply_apply ⟨q,hq⟩)
  refine ⟨C,z,?_⟩
  rw [←core_graph_scaled c s C z,hz]
  exact congrArg Subtype.val ((scaleActualHomeo c s hs).right_inv p)

theorem actualFamilyLocalInvariance (c r R a b l u B : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l)
    (hr : 0<r) (hrR : r≤R) (hra : r^2<a) (hab : a<b) (hbB : b<B) (hBR : B<R^2)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G, H p=replacementPrescription c r R a b l u hc G p)
    (hstatic : ∀ s (x : P), B<‖x.1‖→spatialHamiltonianField H (s,x)=0)
    (t : ℝ) (ht : t∈Ioo l u) (x : P) (hx : (t,x)∈jointReplacement c r R a b l u hc G) :
    ∀ᶠ s in 𝓝 t, (s,globalFieldFlow (spatialHamiltonianField H)
      (spatialHamiltonianField_smooth H hH) (spatialHamiltonianField_compact H hk) t x s)∈
        jointReplacement c r R a b l u hc G := by
  let V := spatialHamiltonianField H
  have hV := spatialHamiltonianField_smooth H hH
  have hkV := spatialHamiltonianField_compact H hk
  have ht0 : t≠0 := (hl.trans ht.1).ne'
  have haR := hab.trans (hbB.trans hBR)
  by_cases hxa : ‖x.1‖<a
  · obtain ⟨hs,p,hp,_,_⟩ := jointReplacement_inner_exists c r R a b l u hc hG hl hab hsub hInj hra (t,x) hx hxa
    obtain ⟨C,z,hz⟩ := scaledPoint_chart c t hc ht0 p
    have hzx : innerJointGraph C (t,z.val)=x := hz.trans hp
    have hn := primitive_chart_tangent_nonzero C z
    have hex : ∃ useX : Bool, (t,z.val)∈innerLiftDomain C a l u useX := by
      by_cases hdx : C.dx z.val=0
      · have hdy : C.dy z.val≠0 := fun h=>hn (Prod.ext hdx h)
        exact ⟨false,ht,z.property,by rw [hzx]; exact hxa,hdy⟩
      · exact ⟨true,ht,z.property,by rw [hzx]; exact hxa,hdx⟩
    obtain ⟨useX,huse⟩ := hex
    obtain ⟨f,hf,hD⟩ := actualWideCoreFlow_local c r R a b l u hc hG hl hr hrR hra haR hab hsub hInj
      H hH hk hpres C useX t z.val huse
    rw [hzx] at hD
    filter_upwards [hD] with s hs
    rw [hs.2]
    exact wideCoreGraph_mem c r R a b l u hc hG hr hrR haR hab hsub s (Ioo_subset_Icc_self hs.1.1)
      (hl.trans hs.1.1.1).ne' C ⟨f s,hs.1.2.1⟩ hs.1.2.2.1
  · have hlo : r^2<‖x.1‖ := hra.trans_le (le_of_not_gt hxa)
    have hAnn : (t,x)∈jointAnnularPiece c r R a b l u hc G :=
      hx.resolve_left (fun hi=>not_le_of_gt hlo hi.2.1)
    obtain ⟨p,hp,he⟩ := hAnn
    have he' := (jointNormalizedGraph_value c r R a b hc G p.1 (hl.trans_le hp.1.1).ne' p.2).symm.trans he
    have hpT : p.1=t := congrArg Prod.fst he'
    have hpx : normalizedGraph c p.1 r R a b hc (hl.trans_le hp.1.1).ne' G p.2=x := congrArg Prod.snd he'
    let w := p.2
    have hw : w∈fixedAnnulus r R := hp.2
    have h1 : x.1=w^2 := (congrArg Prod.fst hpx).symm
    have hgw : jointCutoffGraph c r R a b hc G (t,w)=x := by
      have heq : jointCutoffGraph c r R a b hc G (p.1,w)=x :=
        (jointCutoffGraph_value c r R a b hc G p.1 (hl.trans_le hp.1.1).ne' w).trans hpx
      rw [hpT] at heq; exact heq
    by_cases hxb : B<‖x.1‖
    · have hfix := globalFieldFlow_stationary V hV hkV t x (fun s=>hstatic s x hxb)
      have hnorm : b<Complex.normSq w := by rw [normSq_square_norm,←h1]; exact hbB.trans hxb
      have houter : normalizedGraph c t r R a b hc ht0 G w=(w^2,w^3) :=
        Prod.ext rfl (normalizedCutoff_outer c t r R a b hc ht0 G hab w (hsub t (Ioo_subset_Icc_self ht) hw) hnorm)
      have hxv : x=(w^2,w^3) := hgw.symm.trans ((jointCutoffGraph_value c r R a b hc G t ht0 w).trans houter)
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      rw [hfix]
      right
      refine ⟨(s,w),⟨Ioo_subset_Icc_self hs,hw⟩,?_⟩
      have hs0 : s≠0 := (hl.trans hs.1).ne'
      rw [jointNormalizedGraph_value c r R a b hc G s hs0 w,hxv]
      exact congrArg (fun y : P=>(s,y)) (Prod.ext rfl (normalizedCutoff_outer c s r R a b hc hs0 G hab w
        (hsub s (Ioo_subset_Icc_self hs) hw) hnorm))
    · have hwu : ‖w‖<R := by
        have h : ‖w‖^2<R^2 := by rw [←norm_pow,←h1]; exact (le_of_not_gt hxb).trans_lt hBR
        nlinarith [norm_nonneg w,hr.le.trans hrR]
      have hwl : r<‖w‖ := by
        have h : r^2<‖w‖^2 := by rw [←norm_pow,←h1]; exact hlo
        nlinarith [norm_nonneg w]
      have hgood := hsub t (Ioo_subset_Icc_self ht) hw
      have hR : (R:ℂ)∈annulusGood c t := hsub t (Ioo_subset_Icc_self ht)
        ⟨by simpa [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)] using hrR,
          by simp [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)]⟩
      have hdom : (t,w)∈annularLiftDomain c r R l u := ⟨ht,hwl,hwu,ht0,hgood,hR⟩
      obtain ⟨f,hf,hD⟩ := actualAnnulusFlow_local c r R a b l u hc hG hl hra hab hsub hInj H hH hk hpres t w hdom
      rw [hgw] at hD
      filter_upwards [hD] with s hs
      rw [hs.2]
      exact Or.inr ⟨(s,f s),⟨Ioo_subset_Icc_self hs.1.1,hs.1.2.1.le,hs.1.2.2.1.le⟩,rfl⟩

#print axioms actualFamilyLocalInvariance
end ThomasYauPrimitive
