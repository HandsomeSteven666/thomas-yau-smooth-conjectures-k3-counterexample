import InnerReplacementHomeo
import K3CapHomeo
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauPrimitive ThomasYauProjection ThomasYauClosedPaths ThomasYauInner
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem replacement_outer_seam (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (hr : 0<r) (hrR : r<R) (hab : a<b) (hbR : b<R^2)
    (hsub : fixedAnnulus r R⊆annulusGood c s) :
    replacementSet c s r R a b hc hs G ∩ exteriorPiece R =
      cuspParam '' Metric.sphere 0 R := by
  ext p
  constructor
  · rintro ⟨hp,hout⟩
    rcases hp with hi|⟨w,hw,rfl⟩
    · exfalso
      have h1 : R^2≤‖p.1‖ := hout.1
      nlinarith [hi.1,mul_pos (sub_pos.mpr hrR) (show 0<R+r by linarith)]
    · have hn : ‖w‖=R := by
        have hh : R^2≤‖w^2‖ := hout.1
        rw [norm_pow] at hh
        apply le_antisymm hw.2
        by_contra! hbad
        nlinarith [mul_pos (sub_pos.mpr hbad) (show 0<R+‖w‖ by linarith [norm_nonneg w])]
      have hh : b<Complex.normSq w := by rw [normSq_square_norm,norm_pow,hn]; exact hbR
      exact ⟨w,by simpa [Metric.mem_sphere,dist_zero_right] using hn,
        Prod.ext rfl (normalizedCutoff_outer c s r R a b hc hs G hab w (hsub hw) hh).symm⟩
  · rintro ⟨w,hw,rfl⟩
    have hn : ‖w‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using hw
    have hw' : w∈fixedAnnulus r R := ⟨by rw [hn]; exact hrR.le, hn.le⟩
    have hh : b<Complex.normSq w := by rw [normSq_square_norm,norm_pow,hn]; exact hbR
    refine ⟨Or.inr ⟨w,hw',Prod.ext rfl (normalizedCutoff_outer c s r R a b hc hs G hab w (hsub hw') hh)⟩,?_⟩
    exact ⟨by change R^2≤‖w^2‖; rw [norm_pow,hn],by change (w^3)^2=(w^2)^3; ring⟩

theorem global_outer_seam (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (hr : 0<r) (hrR : r<R) (hab : a<b) (hbR : b<R^2)
    (hsub : fixedAnnulus r R⊆annulusGood c s) :
    chartImage e he (replacementSet c s r R a b hc hs G) ∩ exteriorCap e he R =
      chartImage e he (cuspParam '' Metric.sphere 0 R) := by
  have hh (z : e.target) : actualDarbouxEmbed e he z∈exteriorCap e he R ↔ z.val∈exteriorPiece R := by
    unfold exteriorCap cutOpen
    rw [mem_diff,actualDarbouxEmbed_cusp e he hdef,chartImage_membership]
    simp [cuspDefect,exteriorPiece,not_lt,sub_eq_zero]
    tauto
  ext m
  constructor
  · rintro ⟨⟨z,hz,rfl⟩,hp⟩
    exact ⟨z, (replacement_outer_seam c s r R a b hc hs G hr hrR hab hbR hsub) ▸ ⟨hz,(hh z).mp hp⟩,rfl⟩
  · rintro ⟨z,hz,rfl⟩
    rw [← replacement_outer_seam c s r R a b hc hs G hr hrR hab hbR hsub] at hz
    exact ⟨⟨z,hz.1,rfl⟩,(hh z).mpr hz.2⟩
#print axioms replacement_outer_seam
#print axioms global_outer_seam
end ThomasYauCuspChart
