import K3ActualChordLift
import K3AnnulusFluxTime
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauInner
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem actual_K3_torus_family_with_chords (k : ℂ) (hk : k≠0) :
    ∃ (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (G : Curve c→ℝ) (q : ℂ→ℂ)
      (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (r R a b δ : ℝ),
      ActualRealExact c G ∧ q 0≠0 ∧ 0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<R^2 ∧ 0<δ ∧
      (e:P→P)=weightedMap q ∧
      (∀ p∈e.source, ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v) ∧
      ∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) δ),
        ∃ (hss : s^2≤r^2) (ht : replacementSet c s r R a b hc.1 hs.1.ne' G⊆e.target),
          IsCompact (globalReplacement e he c s r R a b hc.1 hs.1.ne' G) ∧
          Nonempty (globalReplacement e he c s r R a b hc.1 hs.1.ne' G ≃ₜ PeriodicTorus) ∧
          (Continuous (actualK3ChordPoint e he c s r R a b hc hs.1.ne' G ht hss true) ∧
            Continuous (actualK3ChordPoint e he c s r R a b hc hs.1.ne' G ht hss false)) ∧
          (range (actualK3ChordPoint e he c s r R a b hc hs.1.ne' G ht hss true) ∩
            range (actualK3ChordPoint e he c s r R a b hc hs.1.ne' G ht hss false)=
              {actualK3ChordPoint e he c s r R a b hc hs.1.ne' G ht hss true 0}) := by
  obtain ⟨c,hc,G,hG⟩ := actual_real_period_exact
  obtain ⟨q,e,hs0,ht0,hmap,he,hd⟩ := actual_darboux_homeo k hk
  have hq := qzero_ne_from_wedge k hk q (hd 0 hs0).2.2
  obtain ⟨R,hR,hR1,hV⟩ := exists_patch_inside e.target e.open_target ht0
  let r := R/2
  let a := R^2/2
  let b := 3*R^2/4
  have hr : 0<r := by dsimp [r]; positivity
  have hrR : r<R := by dsimp [r]; linarith
  have hra : r^2<a := by dsimp [r,a]; nlinarith [sq_pos_of_pos hR]
  have hab : a<b := by dsimp [a,b]; nlinarith [sq_pos_of_pos hR]
  have hbR : b<R^2 := by dsimp [b]; nlinarith [sq_pos_of_pos hR]
  obtain ⟨δ₁,hδ₁,hsmall⟩ := normalizedCutoff_small c r R a b hc hr hrR.le
  obtain ⟨δ₂,hδ₂,hemb⟩ := actual_annulus_embedding c r R a b hc hr hrR.le
  let δ := min (r/2) (min δ₁ δ₂)
  have hδ : 0<δ := lt_min (by positivity) (lt_min hδ₁ hδ₂)
  refine ⟨c,hc,G,q,e,he,r,R,a,b,δ,hG,hq,hr,hrR,hra,hab,hbR,hδ,hmap,fun p hp => (hd p hp).2.2,?_⟩
  intro s hs
  have hs1 : s∈Ioo (0:ℝ) δ₁ := ⟨hs.1,hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hs2 : s∈Ioo (0:ℝ) δ₂ := ⟨hs.1,hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hs3 : s<r/2 := hs.2.trans_le (min_le_left _ _)
  have hss : s^2≤r^2/4 := by nlinarith [hs.1,mul_nonneg hs.1.le (sub_nonneg.mpr hs3.le)]
  obtain ⟨hsub,herror⟩ := hsmall s hs1 hG
  have ht := (replacement_bound c s r R a b ⟨hc.1.le,hc.2.le⟩ hc.1 hs.1.ne' G hr hrR.le hss herror).trans hV
  have hK := replacement_compact c s r R a b ⟨hc.1.le,hc.2.le⟩ hc.1 hs.1.ne' hG hr hrR.le hss hsub
  have hdisc (w : ℂ) (hw : ‖w‖≤R) : cuspParam w∈e.target := by
    apply hV
    change w^2∈Metric.closedBall (0:ℂ) (R^2) ∧ w^3∈Metric.closedBall (0:ℂ) (2*R^3)
    simp only [Metric.mem_closedBall,dist_zero_right,norm_pow]
    have h3 : ‖w‖^3≤R^3 := by gcongr
    exact ⟨by gcongr,by nlinarith [show 0≤R^3 by positivity]⟩
  obtain ⟨H⟩ := actualReplacement_ellipticTopology q hq e he hmap (fun p hp => (hd p hp).2.1)
    c s r R a b hc hs.1.ne' hG hr hrR hss hab hra hbR hsub (hemb s hs2 hG).1 ht hdisc
  have hss' : s^2≤r^2 := by nlinarith [sq_nonneg r]
  exact ⟨hss',ht,globalReplacement_compact e he c s r R a b hc.1 hs.1.ne' G hK ht,
    ⟨H.trans (actualPeriodicTorusHomeo c s hc hs.1.ne')⟩,
    ⟨actualK3ChordPoint_cont e he c s r R a b hc hs.1.ne' G ht hss' true,
      actualK3ChordPoint_cont e he c s r R a b hc hs.1.ne' G ht hss' false⟩,
    actualK3Chord_unique_cross e he c s r R a b hc hs.1.ne' G ht hss'⟩

#print axioms actual_K3_torus_family_with_chords
end ThomasYauCuspChart
