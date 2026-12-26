import CompactDiskGlue
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauPrimitive ThomasYauProjection ThomasYauClosedPaths ThomasYauInner ThomasYauGlue
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def innerBoundaryParam (c s r R : ℝ) (hr : 0<r) (hrR : r<R)
    (hsub : fixedAnnulus r R⊆annulusGood c s) (w : Metric.sphere (0:ℂ) R) : innerPiece c s R := by
  have hn : ‖w.val‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
  have hw : w.val∈fixedAnnulus r R := ⟨by rw [hn]; exact hrR.le,hn.le⟩
  exact ⟨scaledGraph c s w.val, (innerAnnulus_union c s r R hr.le hrR.le hsub).symm ▸ Or.inr ⟨w.val,hw,rfl⟩⟩

def capBoundaryParam (q : ℂ→ℂ) (R : ℝ) (w : Metric.sphere (0:ℂ) R) :
    Metric.closedBall (0:ℂ) (‖q 0‖/R) :=
  ⟨q 0/w.val,by
    have hn : ‖w.val‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
    simp [Metric.mem_closedBall,dist_zero_right,norm_div,hn]⟩

def actualInnerMap (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val))
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target)
    (p : innerPiece c s R) : Model :=
  actualDarbouxEmbed e he ⟨(actualReplacementHomeo c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb p).val,
    ht (actualReplacementHomeo c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb p).property⟩

theorem actualCapGlueHomeo (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hbR : b<R^2) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val))
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target)
    (hdisc : ∀ w : ℂ, ‖w‖≤R → cuspParam w∈e.target) :
    Nonempty ((Quot (glueRel (innerBoundaryParam c s r R hr hrR hsub) (capBoundaryParam q R))) ≃ₜ
      globalReplacement e he c s r R a b hc.1 hs G) := by
  let H := actualReplacementHomeo c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb
  let f := actualInnerMap e he c s r R a b hc hs hG hr hrR hss hab hra hsub hEmb ht
  let D := Metric.closedBall (0:ℂ) (‖q 0‖/R)
  let g : D→Model := fun z => smoothCapEmbedding z.val
  let i := innerBoundaryParam c s r R hr hrR hsub
  let j := capBoundaryParam q R
  have hR : 0<R := hr.trans hrR
  haveI : CompactSpace (innerPiece c s R) := isCompact_iff_compactSpace.mp
    (innerPiece_compact c s R R ⟨hc.1.le,hc.2.le⟩ hR le_rfl (by nlinarith [show r^2≤R^2 by gcongr]))
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf : Function.Injective f := by
    intro p p' hp
    exact H.injective (Subtype.ext (congrArg (fun x : e.target => x.val) ((actualDarbouxEmbed_open e he).injective hp)))
  have hfc : Continuous f := (actualDarbouxEmbed_open e he).continuous.comp
    ((continuous_subtype_val.comp H.continuous).subtype_mk _)
  have hg : Function.Injective g := fun x y h => Subtype.ext (smoothCapEmbedding_embedding.injective h)
  have hgc : Continuous g := smoothCapEmbedding_embedding.continuous.comp continuous_subtype_val
  have hfR : Set.range f = chartImage e he (replacementSet c s r R a b hc.1 hs G) := by
    ext m
    constructor
    · rintro ⟨p,rfl⟩
      exact ⟨⟨(H p).val,ht (H p).property⟩,(H p).property,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      refine ⟨H.symm ⟨p.val,hp⟩,?_⟩
      unfold f actualInnerMap
      change actualDarbouxEmbed e he ⟨(H (H.symm ⟨p.val,hp⟩)).val,_⟩=_
      congr 1
      apply Subtype.ext
      exact congrArg (fun x : replacementSet c s r R a b hc.1 hs G => x.val) (H.apply_symm_apply ⟨p.val,hp⟩)
  have hgR : Set.range g = exteriorCap e he R := by
    rw [exteriorCap_eq_disk_image q hq e he hmap hdef R hR (fun w hw => hdisc w hw.le)]
    ext m
    exact ⟨fun ⟨z,hz⟩ => ⟨z.val,z.property,hz⟩,fun ⟨z,hz,hh⟩ => ⟨⟨z,hz⟩,hh⟩⟩
  have hcomm (w : Metric.sphere (0:ℂ) R) : f (i w)=g (j w) := by
    have hn : ‖w.val‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
    have h1 : (H (i w)).val=cuspParam w.val := replacementHomeo_on_boundary c s r R a b hc hs hG hr hrR hss hab hra hbR hsub hEmb w.val w.property (i w).property
    have hh := (seam_cap_coordinate q hq e he hmap hdef R hR w.val w.property (hdisc w.val hn.le)).1
    change actualDarbouxEmbed e he ⟨(H (i w)).val,_⟩=smoothCapEmbedding (q 0/w.val)
    rw [show (⟨(H (i w)).val,ht (H (i w)).property⟩ : e.target)=⟨cuspParam w.val,hdisc w.val hn.le⟩ from Subtype.ext h1]
    exact hh
  have hcross (p : innerPiece c s R) (z : D) : f p=g z ↔ ∃ w, i w=p ∧ j w=z := by
    constructor
    · intro hz
      have hh : f p∈chartImage e he (replacementSet c s r R a b hc.1 hs G) ∩ exteriorCap e he R :=
        ⟨hfR ▸ ⟨p,rfl⟩,hgR ▸ ⟨z,hz.symm⟩⟩
      rw [global_outer_seam e he hdef c s r R a b hc.1 hs G hr hrR hab hbR hsub] at hh
      obtain ⟨p',⟨w,hw,hwp⟩,hp'⟩ := hh
      let ww : Metric.sphere (0:ℂ) R := ⟨w,hw⟩
      have hn : ‖w‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using hw
      have heq : (⟨cuspParam w,hdisc w hn.le⟩ : e.target)=p' := Subtype.ext hwp
      have hcap := (seam_cap_coordinate q hq e he hmap hdef R hR w hw (hdisc w hn.le)).1
      rw [heq,hp'] at hcap
      have hgz : f p=g (j ww) := hcap
      have hip : i ww=p := hf ((hcomm ww).trans hgz.symm)
      exact ⟨ww,hip,hg (hgz.symm.trans hz)⟩
    · rintro ⟨w,rfl,rfl⟩
      exact hcomm w
  exact ⟨(diskGlueHomeo f g i j hfc hgc hf hg hcross).trans (Homeomorph.setCongr (by rw [hfR,hgR]; rfl))⟩
#print axioms actualCapGlueHomeo
end ThomasYauCuspChart
