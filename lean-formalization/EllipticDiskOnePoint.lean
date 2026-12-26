import EllipticExteriorHomeo
open scoped Topology
noncomputable section
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart
namespace ThomasYauInner

def capDisk (Q : ℂ) (R : ℝ) := Metric.closedBall (0:ℂ) (‖Q‖/R)

theorem capDisk_inv_outer (Q : ℂ) (hQ : Q≠0) (R : ℝ) (hR : 0<R)
    (z : capDisk Q R) (hz : z.val≠0) : Q/z.val∈outerW R := by
  change R≤‖Q/z.val‖
  rw [norm_div]
  apply (le_div_iff₀ (norm_pos_iff.mpr hz)).mpr
  have h := z.property
  change z.val∈Metric.closedBall (0:ℂ) (‖Q‖/R) at h
  rw [Metric.mem_closedBall,dist_zero_right] at h
  nlinarith [(le_div_iff₀ hR).mp h]

def ellipticDiskMap (c s R : ℝ) (hc : 0<c) (hR : 0<R) (Q : ℂ) (hQ : Q≠0)
    (z : capDisk Q R) : OnePoint (Scaled c s) :=
  if hz : z.val=0 then OnePoint.infty else
    (outerParam c s R hc hR ⟨Q/z.val,capDisk_inv_outer Q hQ R hR z hz⟩).val

theorem ellipticDiskMap_ne (c s R : ℝ) (hc : 0<c) (hR : 0<R) (Q : ℂ) (hQ : Q≠0)
    (z : capDisk Q R) (hz : z.val≠0) :
    ellipticDiskMap c s R hc hR Q hQ z =
      ((outerParam c s R hc hR ⟨Q/z.val,capDisk_inv_outer Q hQ R hR z hz⟩).val : OnePoint (Scaled c s)) := by
  simp [ellipticDiskMap,hz]

theorem ellipticDiskMap_cont (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (Q : ℂ) (hQ : Q≠0) : Continuous (ellipticDiskMap c s R hc.1 hR Q hQ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z.val=0
  · rw [ContinuousAt,show ellipticDiskMap c s R hc.1 hR Q hQ z=OnePoint.infty by simp [ellipticDiskMap,hz]]
    apply OnePoint.le_nhds_infty.mpr
    intro K hK hKc
    obtain ⟨M,hM⟩ := (hKc.image (continuous_norm.comp (continuous_fst.comp continuous_subtype_val))).bddAbove
    let δ := ‖Q‖/(max M 1+1)
    have hδ : 0<δ := div_pos (norm_pos_iff.mpr hQ) (by linarith [le_max_right M 1])
    change (ellipticDiskMap c s R hc.1 hR Q hQ) ⁻¹' ((↑) '' Kᶜ ∪ {OnePoint.infty}) ∈ 𝓝 z
    apply Metric.mem_nhds_iff.mpr
    refine ⟨δ,hδ,?_⟩
    intro u hu
    have hu' : ‖u.val‖<δ := by
      change dist u z<δ at hu
      change dist u.val z.val<δ at hu
      rw [hz,dist_zero_right] at hu
      exact hu
    by_cases hu0 : u.val=0
    · simp [ellipticDiskMap,hu0]
    · rw [mem_preimage,ellipticDiskMap_ne c s R hc.1 hR Q hQ u hu0]
      let w : outerW R := ⟨Q/u.val,capDisk_inv_outer Q hQ R hR u hu0⟩
      refine Or.inl ⟨(outerParam c s R hc.1 hR w).val,?_ ,rfl⟩
      intro hbad
      have hbound : ‖(outerParam c s R hc.1 hR w).val.val.1‖≤M := hM ⟨_,hbad,rfl⟩
      rw [outerParam_val] at hbound
      change ‖(Q/u.val)^2‖≤M at hbound
      rw [norm_pow,norm_div] at hbound
      have h1 : max M 1+1 < ‖Q‖/‖u.val‖ := by
        apply (lt_div_iff₀ (norm_pos_iff.mpr hu0)).mpr
        have h2 := (lt_div_iff₀ (show 0<max M 1+1 by linarith [le_max_right M 1])).mp hu'
        linarith
      nlinarith [le_max_left M 1,le_max_right M 1]
  · let U := {p : capDisk Q R | p.val≠0}
    have ho : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hzU : z∈U := hz
    have h1 : ContinuousOn (fun p : capDisk Q R => Q/p.val) U :=
      continuousOn_const.div continuous_subtype_val.continuousOn (fun p hp => hp)
    let f : U → outerW R := fun p => ⟨Q/p.val.val,capDisk_inv_outer Q hQ R hR p.val p.property⟩
    have hf : Continuous f := (continuousOn_iff_continuous_restrict.mp h1).subtype_mk _
    have hg : Continuous (fun p : U => ellipticDiskMap c s R hc.1 hR Q hQ p.val) :=
      (OnePoint.continuous_coe.comp (continuous_subtype_val.comp ((outerParam_cont c s R hc hR hss).comp hf))).congr
        (fun p => (ellipticDiskMap_ne c s R hc.1 hR Q hQ p.val p.property).symm)
    exact (continuousOn_iff_continuous_restrict.mpr hg).continuousAt (ho.mem_nhds hzU)

#print axioms ellipticDiskMap_cont
end ThomasYauInner
