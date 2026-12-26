import EllipticFiniteBranch
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def infinityOpenHomeo (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    Metric.ball (0:ℂ) (1/R) ≃ₜ infinityOpen c s R := by
  let f := ellipticDiskMap c s R hc.1 hR 1 one_ne_zero
  let H := infinityDiskHomeo c s R hc hR hss
  let A := Metric.ball (0:ℂ) (1/R)
  let B := infinityOpen c s R
  let toD : A→capDisk 1 R := fun z => ⟨z.val,by
    change z.val∈Metric.closedBall (0:ℂ) (‖(1:ℂ)‖/R)
    rw [Metric.mem_closedBall,dist_zero_right,norm_one]
    have hz := z.property
    change z.val∈Metric.ball (0:ℂ) (1/R) at hz
    rw [Metric.mem_ball,dist_zero_right] at hz
    exact hz.le⟩
  let toRange : B→Set.range f := fun p =>
    ⟨p.val,infinityOpen_subset_range c s R hc hR hss p.property⟩
  have Hval (z : capDisk 1 R) : (H z).val=f z := rfl
  let g : A→B := fun z => ⟨f (toD z), (infinityDisk_open_preimage c s R hc hR (toD z)).mpr
    (by
      have hz := z.property
      change z.val∈Metric.ball (0:ℂ) (1/R) at hz
      rw [Metric.mem_ball,dist_zero_right] at hz
      exact hz)⟩
  let h : B→A := fun p => ⟨(H.symm (toRange p)).val,by
    rw [Metric.mem_ball,dist_zero_right]
    apply (infinityDisk_open_preimage c s R hc hR _).mp
    change f (H.symm (toRange p))∈B
    rw [← Hval,H.apply_symm_apply]
    exact p.property⟩
  have hg : Continuous g := ((ellipticDiskMap_cont c s R hc hR hss 1 one_ne_zero).comp
    (continuous_subtype_val.subtype_mk _)).subtype_mk _
  have hh : Continuous h := (continuous_subtype_val.comp
    (H.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  have hl : Function.LeftInverse h g := by
    intro z
    have he : toRange (g z)=H (toD z) := Subtype.ext rfl
    apply Subtype.ext
    change (H.symm (toRange (g z))).val=z.val
    rw [he,H.symm_apply_apply]
  have hr : Function.RightInverse h g := by
    intro p
    have he : toD (h p)=H.symm (toRange p) := Subtype.ext rfl
    apply Subtype.ext
    change f (toD (h p))=p.val
    rw [he,← Hval,H.apply_symm_apply]
  exact ⟨⟨g,h,hl,hr⟩,hg,hh⟩

theorem infinityOpenHomeo_square (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (z : Metric.ball (0:ℂ) (1/R)) :
    inftyBaseCoord (compactEllipticProjection c s (infinityOpenHomeo c s R hc hR hss z).val)=z.val^2 := by
  exact infinity_disk_square c s R hc hR _

#print axioms infinityOpenHomeo
#print axioms infinityOpenHomeo_square
end ThomasYauInner
