import K3CapWeighted
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauCuspFiber
open ThomasYauCuspOnePoint ThomasYauTransitions
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem rawCusp_zero_point : rawCuspModel 0∈cuspPointSet 1 := by
  let m : finiteAffineDomain := actualWZeroHomeo.symm (cuspGraph ((0:ℂ)^2,(0:ℂ)^3))
  obtain ⟨p,hp,he⟩ := m.property
  have hp' : p∈PreimageGood := by change Quot.mk glue p∈finiteAffineDomain; rw [he]; exact m.property
  have h1 : restrictQuot ⟨p,hp'⟩=m := Subtype.ext he
  have h2 := wChart_on_rep ⟨p,hp'⟩
  rw [h1,rawCusp_W] at h2
  have ht : affineT p=1 := (congrArg Prod.fst h2).symm
  have hx : affineX p=0 := by simpa [tripleW] using (congrArg (fun z:E=>z.2.1) h2).symm
  have hy : affineY p=0 := by simpa [tripleW] using (congrArg (fun z:E=>z.2.2) h2).symm
  have hx' : (fiber p).1=0 := by
    unfold affineX at hx
    have h1 : (if side p=false then (1:ℂ) else (base p)⁻¹^4)≠0 := by
      split
      · exact one_ne_zero
      · exact pow_ne_zero _ (inv_ne_zero (hp.1.resolve_left ‹_›))
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hp.2)).resolve_left h1
  have hy' : (fiber p).2.1=0 := by
    unfold affineY at hy
    have h1 : (if side p=false then (1:ℂ) else (base p)⁻¹^6)≠0 := by
      split
      · exact one_ne_zero
      · exact pow_ne_zero _ (inv_ne_zero (hp.1.resolve_left ‹_›))
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right hp.2)).resolve_left h1
  exact ⟨p,he,hp.1,ht,hx',hy'⟩

theorem rawCusp_zero_eq : rawCuspModel 0=(cuspPoint 1 (by norm_num)).val :=
  (cuspPointSet_subsingleton 1) rawCusp_zero_point (cuspPoint_mem 1 (by norm_num))

def smoothCapEmbedding (z : ℂ) : Model := (smoothEmbedding 1 (by norm_num) z).val
theorem smoothCapEmbedding_embedding : IsEmbedding smoothCapEmbedding :=
  IsEmbedding.subtypeVal.comp (smoothEmbedding_isEmbedding 1 (by norm_num))
theorem smoothCapEmbedding_fibre (z : ℂ) : smoothCapEmbedding z∈actualCuspFiber 1 :=
  (smoothEmbedding 1 (by norm_num) z).property
theorem smoothCapEmbedding_ne_cusp (z : ℂ) : smoothCapEmbedding z≠rawCuspModel 0 := by
  intro h
  have hr : smoothEmbedding 1 (by norm_num) z∈Set.range (smoothEmbedding 1 (by norm_num)) := ⟨z,rfl⟩
  rw [smoothEmbedding_range] at hr
  apply hr
  apply Subtype.ext
  rw [← rawCusp_zero_eq]
  exact h
theorem rawCusp_smoothCap (w : ℂ) (hw : w≠0) : smoothCapEmbedding w⁻¹=rawCuspModel w :=
  rawCusp_smoothEmbedding w hw

theorem cap_coordinate_cut (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (R : ℝ) (hR : 0<R)
    (hdisc : ∀ w : ℂ, ‖w‖<R → cuspParam w∈e.target)
    (z : ℂ) :
    smoothCapEmbedding z∈cutOpen e he R ↔ ‖q 0‖/R<‖z‖ := by
  constructor
  · intro hm
    rcases hm with ⟨p,hp,hpe⟩
    have hC : actualDarbouxEmbed e he p∈actualCuspFiber 1 := hpe.symm ▸ smoothCapEmbedding_fibre z
    have hd := (actualDarbouxEmbed_cusp e he hdef p).mp hC
    obtain ⟨w,hw⟩ := cuspParam_surj p.val hd
    have hwt : cuspParam w∈e.target := hw.symm ▸ p.property
    have hep : (⟨cuspParam w,hwt⟩ : e.target)=p := Subtype.ext hw
    rw [← hep,actualDarbouxEmbed_on_cuspParam q hq e he hmap hdef w hwt] at hpe
    have hn : w≠0 := by
      intro h; rw [h,zero_div] at hpe
      exact smoothCapEmbedding_ne_cusp z hpe.symm
    have hnorm : ‖w‖<R := by
      change ‖p.val.1‖<R^2 at hp
      rw [← hw] at hp
      change ‖w^2‖<R^2 at hp
      rw [norm_pow] at hp
      by_contra! hbad; nlinarith [mul_nonneg (sub_nonneg.mpr hbad) (norm_nonneg w)]
    have h1 : smoothCapEmbedding (w/q 0)⁻¹=smoothCapEmbedding z := (rawCusp_smoothCap (w/q 0) (div_ne_zero hn hq)).trans hpe
    have h2 := smoothCapEmbedding_embedding.injective h1
    rw [← h2,norm_inv,norm_div,inv_div]
    exact div_lt_div_of_pos_left (norm_pos_iff.mpr hq) (norm_pos_iff.mpr hn) hnorm
  · intro hz
    have hzn : z≠0 := by
      intro h; rw [h,norm_zero] at hz
      exact (not_lt_of_ge (div_nonneg (norm_nonneg _) hR.le)) hz
    let w := q 0/z
    have hn : w≠0 := div_ne_zero hq hzn
    have hnorm : ‖w‖<R := by
      change ‖q 0/z‖<R
      rw [norm_div]
      apply (div_lt_iff₀ (norm_pos_iff.mpr hzn)).mpr
      nlinarith [(div_lt_iff₀ hR).mp hz]
    have hw := hdisc w hnorm
    refine ⟨⟨cuspParam w,hw⟩,?_ ,?_⟩
    · change ‖w^2‖<R^2
      rw [norm_pow]
      nlinarith [mul_pos (sub_pos.mpr hnorm) (show 0<R+‖w‖ by positivity)]
    · rw [actualDarbouxEmbed_on_cuspParam q hq e he hmap hdef w hw]
      have heq : (w/q 0)⁻¹=z := by dsimp [w]; field_simp [hq,hzn]
      rw [← heq,rawCusp_smoothCap _ (div_ne_zero hn hq)]

#print axioms cap_coordinate_cut
end ThomasYauCuspChart
