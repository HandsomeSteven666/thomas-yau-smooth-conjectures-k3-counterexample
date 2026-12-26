import K3PatchCompact
open scoped Topology ContDiff
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauPrimitive ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspFiber
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def replacementSet (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) : Set P :=
  innerPiece c s r ∪ (normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R)

theorem replacement_bound (c s r R a b : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hc0 : 0<c) (hs : s≠0) (G : Curve c→ℝ) (hr : 0<r) (hR : r≤R)
    (hss : s^2≤r^2/4)
    (hsmall : ∀ w∈fixedAnnulus r R, ‖normalizedCutoff c s r R a b hc0 hs G w-w^3‖<‖w^3‖) :
    replacementSet c s r R a b hc0 hs G ⊆
      Metric.closedBall (0:ℂ) (R^2) ×ˢ Metric.closedBall (0:ℂ) (2*R^3) := by
  intro p hp
  rcases hp with hi|hg
  · obtain ⟨hx,hy⟩ := innerPiece_bound c s r R hc hr hR hss p hi
    exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using hx,by simpa [Metric.mem_closedBall,dist_zero_right] using hy⟩
  · obtain ⟨w,hw,rfl⟩ := hg
    have hR0 : 0≤R := hr.le.trans hR
    have h1 : ‖w^2‖≤R^2 := by rw [norm_pow]; gcongr; exact hw.2
    have h2 : ‖normalizedCutoff c s r R a b hc0 hs G w‖≤2*R^3 := by
      calc
        _ = ‖(normalizedCutoff c s r R a b hc0 hs G w-w^3)+w^3‖ := by rw [sub_add_cancel]
        _ ≤ ‖normalizedCutoff c s r R a b hc0 hs G w-w^3‖+‖w^3‖ := norm_add_le _ _
        _ ≤ ‖w^3‖+‖w^3‖ := add_le_add_right (hsmall w hw).le _
        _ ≤ 2*R^3 := by
          rw [norm_pow]
          have hh : ‖w‖^3≤R^3 := by gcongr; exact hw.2
          linarith
    exact ⟨by simpa [normalizedGraph,Metric.mem_closedBall,dist_zero_right] using h1,
      by simpa [normalizedGraph,Metric.mem_closedBall,dist_zero_right] using h2⟩

theorem replacement_compact (c s r R a b : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hc0 : 0<c) (hs : s≠0) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (hr : 0<r) (hR : r≤R) (hss : s^2≤r^2/4)
    (hsub : fixedAnnulus r R⊆annulusGood c s) :
    IsCompact (replacementSet c s r R a b hc0 hs G) := by
  apply (innerPiece_compact c s r R hc hr hR hss).union
  apply (fixedAnnulus_compact r R).image_of_continuousOn
  exact (continuousOn_id.pow 2).prodMk
    ((normalizedCutoff_smooth c s r R a b hc0 hs hG).continuousOn.mono hsub)

theorem exists_small_replacement (e : PartialHomeomorph P P) (h0 : (0:P)∈e.target)
    (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) :
    ∃ r R a b δ : ℝ, 0<r ∧ r<R ∧ r^2<a ∧ a<b ∧ b<R^2 ∧ 0<δ ∧
      ∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) δ) {G : Curve c→ℝ} (hG : ActualRealExact c G),
      replacementSet c s r R a b hc.1 hs.1.ne' G⊆e.target ∧
      IsCompact (replacementSet c s r R a b hc.1 hs.1.ne' G) ∧
      fixedAnnulus r R⊆annulusGood c s ∧
      IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs.1.ne' G w.val) := by
  obtain ⟨R,hR,hR1,hV⟩ := exists_patch_inside e.target e.open_target h0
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
  refine ⟨r,R,a,b,δ,hr,hrR,hra,hab,hbR,hδ,?_⟩
  intro s hs G hG
  have hs1 : s∈Ioo (0:ℝ) δ₁ := ⟨hs.1,hs.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hs2 : s∈Ioo (0:ℝ) δ₂ := ⟨hs.1,hs.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  have hs3 : s<r/2 := hs.2.trans_le (min_le_left _ _)
  have hss : s^2≤r^2/4 := by nlinarith [hs.1,mul_nonneg hs.1.le (sub_nonneg.mpr hs3.le)]
  obtain ⟨hsub,herror⟩ := hsmall s hs1 hG
  refine ⟨?_ ,replacement_compact c s r R a b ⟨hc.1.le,hc.2.le⟩ hc.1 hs.1.ne' hG hr hrR.le hss hsub,
    hsub,(hemb s hs2 hG).1⟩
  exact (replacement_bound c s r R a b ⟨hc.1.le,hc.2.le⟩ hc.1 hs.1.ne' G hr hrR.le hss herror).trans hV

#print axioms replacement_bound
#print axioms replacement_compact
#print axioms exists_small_replacement
end ThomasYauCuspChart
