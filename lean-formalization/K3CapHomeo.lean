import K3CapDisk
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauCuspOnePoint
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def exteriorCap (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (R : ℝ) : Set Model :=
  actualCuspFiber 1 \ cutOpen e he R

theorem rawCusp_zero_cut (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (R : ℝ) (hR : 0<R) (hdisc : ∀ w : ℂ, ‖w‖<R → cuspParam w∈e.target) :
    rawCuspModel 0∈cutOpen e he R := by
  have h0 := hdisc 0 (by simpa using hR)
  have h := actualDarbouxEmbed_on_cuspParam q hq e he hmap hdef 0 h0
  rw [zero_div] at h
  rw [← h]
  exact ⟨⟨cuspParam 0,h0⟩,by simpa [cuspParam] using sq_pos_of_pos hR,rfl⟩

theorem exteriorCap_eq_disk_image (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (R : ℝ) (hR : 0<R) (hdisc : ∀ w : ℂ, ‖w‖<R → cuspParam w∈e.target) :
    exteriorCap e he R = smoothCapEmbedding '' Metric.closedBall 0 (‖q 0‖/R) := by
  ext m
  constructor
  · rintro ⟨hm,hcut⟩
    have hne : (⟨m,hm⟩ : actualCuspFiber 1)≠cuspPoint 1 (by norm_num) := by
      intro h
      apply hcut
      have heq := congrArg Subtype.val h
      rw [← rawCusp_zero_eq] at heq
      change m=rawCuspModel 0 at heq
      rw [heq]
      exact rawCusp_zero_cut q hq e he hmap hdef R hR hdisc
    have hm' : (⟨m,hm⟩ : actualCuspFiber 1)∈Set.range (smoothEmbedding 1 (by norm_num)) := by
      rw [smoothEmbedding_range]; exact hne
    obtain ⟨z,hz⟩ := hm'
    have hz' : smoothCapEmbedding z=m := congrArg Subtype.val hz
    refine ⟨z,?_ ,hz'⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_not_gt
    intro hbad
    exact hcut (hz' ▸ (cap_coordinate_cut q hq e he hmap hdef R hR hdisc z).mpr hbad)
  · rintro ⟨z,hz,rfl⟩
    refine ⟨smoothCapEmbedding_fibre z,?_⟩
    intro hcut
    have h := (cap_coordinate_cut q hq e he hmap hdef R hR hdisc z).mp hcut
    exact (not_lt_of_ge (by simpa [Metric.mem_closedBall,dist_zero_right] using hz)) h

theorem exteriorCap_disk_homeo (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (R : ℝ) (hR : 0<R) (hdisc : ∀ w : ℂ, ‖w‖<R → cuspParam w∈e.target) :
    Nonempty ((Metric.closedBall (0:ℂ) (‖q 0‖/R)) ≃ₜ exteriorCap e he R) := by
  let D := Metric.closedBall (0:ℂ) (‖q 0‖/R)
  let S := exteriorCap e he R
  have heq : S=smoothCapEmbedding '' D := exteriorCap_eq_disk_image q hq e he hmap hdef R hR hdisc
  let f : D→S := fun z => ⟨smoothCapEmbedding z.val,by rw [heq]; exact ⟨z.val,z.property,rfl⟩⟩
  have hcont : Continuous f := (smoothCapEmbedding_embedding.continuous.comp continuous_subtype_val).subtype_mk _
  have hinj : Function.Injective f := by
    intro z w he
    apply Subtype.ext
    have hh : smoothCapEmbedding z.val=smoothCapEmbedding w.val := congrArg (fun x : S => x.val) he
    exact smoothCapEmbedding_embedding.injective hh
  have hsurj : Function.Surjective f := by
    intro z
    have hz : z.val∈smoothCapEmbedding '' D := Eq.mp (congrArg (fun T : Set Model => z.val∈T) heq) z.property
    obtain ⟨w,hw,hww⟩ := hz
    exact ⟨⟨w,hw⟩,Subtype.ext hww⟩
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  exact ⟨(hcont.isClosedEmbedding hinj).isEmbedding.toHomeomorphOfSurjective hsurj⟩

theorem smallTarget_has_cap_disk (k : ℂ) (hk : k≠0) :
    ∃ (q : ℂ→ℂ) (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
      (R : ℝ), 0<R ∧ q 0≠0 ∧ 0∈e.target ∧
      (Metric.closedBall (0:ℂ) (R^2) ×ˢ Metric.closedBall (0:ℂ) (2*R^3))⊆e.target ∧
      Nonempty ((Metric.closedBall (0:ℂ) (‖q 0‖/R)) ≃ₜ exteriorCap e he R) := by
  obtain ⟨q,e,he0,ht0,hmap,he,hd⟩ := actual_darboux_homeo k hk
  have hq := qzero_ne_from_wedge k hk q (hd 0 he0).2.2
  obtain ⟨R,hR,hR1,hpol⟩ := exists_patch_inside e.target e.open_target ht0
  have hdisc (w : ℂ) (hw : ‖w‖<R) : cuspParam w∈e.target := by
    apply hpol
    change w^2∈Metric.closedBall (0:ℂ) (R^2) ∧ w^3∈Metric.closedBall (0:ℂ) (2*R^3)
    simp only [Metric.mem_closedBall,dist_zero_right,norm_pow]
    have h3 : ‖w‖^3≤R^3 := by gcongr
    exact ⟨by gcongr,by nlinarith [show 0≤R^3 by positivity]⟩
  exact ⟨q,e,he,R,hR,hq,ht0,hpol,exteriorCap_disk_homeo q hq e he hmap
    (fun p hp => (hd p hp).2.1) R hR hdisc⟩

#print axioms exteriorCap_eq_disk_image
#print axioms exteriorCap_disk_homeo
#print axioms smallTarget_has_cap_disk
end ThomasYauCuspChart
