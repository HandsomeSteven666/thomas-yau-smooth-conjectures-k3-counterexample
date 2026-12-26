import K3CapSeam
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauPrimitive ThomasYauProjection ThomasYauClosedPaths ThomasYauInner
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem seam_cap_coordinate (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (R : ℝ) (hR : 0<R) (w : ℂ) (hw : w∈Metric.sphere 0 R)
    (hwt : cuspParam w∈e.target) :
    actualDarbouxEmbed e he ⟨cuspParam w,hwt⟩=smoothCapEmbedding (q 0/w) ∧
    q 0/w∈Metric.sphere 0 (‖q 0‖/R) := by
  have hn : ‖w‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  have hw0 : w≠0 := norm_pos_iff.mp (hn.symm ▸ hR)
  have hh := actualDarbouxEmbed_on_cuspParam q hq e he hmap hdef w hwt
  rw [hh,← rawCusp_smoothCap _ (div_ne_zero hw0 hq),inv_div]
  exact ⟨rfl,by simp [Metric.mem_sphere,dist_zero_right,norm_div,hn]⟩

theorem seam_full_cap_boundary (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (R : ℝ) (hR : 0<R)
    (hdisc : ∀ w∈Metric.sphere (0:ℂ) R, cuspParam w∈e.target) :
    chartImage e he (cuspParam '' Metric.sphere 0 R) =
      smoothCapEmbedding '' Metric.sphere 0 (‖q 0‖/R) := by
  ext m
  constructor
  · rintro ⟨p,⟨w,hw,hwp⟩,rfl⟩
    have h : (⟨cuspParam w,hdisc w hw⟩ : e.target)=p := Subtype.ext hwp
    rw [← h]
    obtain ⟨heq,hz⟩ := seam_cap_coordinate q hq e he hmap hdef R hR w hw (hdisc w hw)
    exact ⟨q 0/w,hz,heq.symm⟩
  · rintro ⟨z,hz,rfl⟩
    have hn : ‖z‖=‖q 0‖/R := by simpa [Metric.mem_sphere,dist_zero_right] using hz
    have hz0 : z≠0 := norm_pos_iff.mp (hn.symm ▸ div_pos (norm_pos_iff.mpr hq) hR)
    let w := q 0/z
    have hw : w∈Metric.sphere 0 R := by
      rw [Metric.mem_sphere,dist_zero_right]
      dsimp [w]
      rw [norm_div,hn]
      field_simp [hR.ne', (norm_pos_iff.mpr hq).ne']
    obtain ⟨heq,_⟩ := seam_cap_coordinate q hq e he hmap hdef R hR w hw (hdisc w hw)
    have hh : q 0/w=z := by dsimp [w]; field_simp [hz0,hq]
    rw [hh] at heq
    exact ⟨⟨cuspParam w,hdisc w hw⟩,⟨w,hw,rfl⟩,heq⟩

#print axioms seam_cap_coordinate
#print axioms seam_full_cap_boundary
end ThomasYauCuspChart
