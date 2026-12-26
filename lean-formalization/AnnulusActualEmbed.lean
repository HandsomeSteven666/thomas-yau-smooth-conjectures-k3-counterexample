import AnnulusUniform
open scoped Topology ContDiff
noncomputable section
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def normalizedGraph (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (w : ℂ) : ℂ × ℂ := (w^2,normalizedCutoff c s r R a b hc hs G w)

theorem actual_annulus_embedding (c r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1)
    (hr : 0<r) (hR : r≤R) :
    ∃ δ>0, ∀ (s : ℝ) (hs : s∈Ioo (0:ℝ) δ) {G : Curve c→ℝ} (hG : ActualRealExact c G),
      IsClosedEmbedding (fun w : fixedAnnulus r R =>
        normalizedGraph c s r R a b hc.1 hs.1.ne' G w.val) ∧
      fixedAnnulus r R⊆annulusGood c s ∧
      (∀ w∈fixedAnnulus r R, Function.Injective
        (fderiv ℝ (normalizedGraph c s r R a b hc.1 hs.1.ne' G) w)) ∧
      (∀ w∈fixedAnnulus r R, ∀ u v : ℂ,
        ((fderiv ℝ (normalizedCutoff c s r R a b hc.1 hs.1.ne' G) w u)*(2*w)*v -
          (fderiv ℝ (normalizedCutoff c s r R a b hc.1 hs.1.ne' G) w v)*(2*w)*u).re=0) := by
  obtain ⟨δ,hδ,h⟩ := normalizedCutoff_small c r R a b hc hr hR
  refine ⟨δ,hδ,fun s hs G hG => ?_⟩
  obtain ⟨hsub,herror⟩ := h s hs hG
  refine ⟨?_,hsub,fun w hw => normalizedCutoff_immersed c s r R a b hc.1 hs.1.ne' hG w (hsub hw),
    fun w hw => normalizedCutoff_lagrangian c s r R a b hc.1 hs.1.ne' hG w (hsub hw)⟩
  haveI : CompactSpace (fixedAnnulus r R) := isCompact_iff_compactSpace.mp (fixedAnnulus_compact r R)
  have hC : ContinuousOn (normalizedGraph c s r R a b hc.1 hs.1.ne' G) (fixedAnnulus r R) := by
    exact (continuousOn_id.pow 2).prodMk
      ((normalizedCutoff_smooth c s r R a b hc.1 hs.1.ne' hG).continuousOn.mono hsub)
  apply Continuous.isClosedEmbedding (continuousOn_iff_continuous_restrict.mp hC)
  intro w z he
  apply Subtype.ext
  exact annulusGraph_inj herror w.property z.property he

theorem annulusRatio_neg (c s : ℝ) (w : ℂ) : annulusRatio c s (-w)=annulusRatio c s w := by
  unfold annulusRatio
  ring_nf

theorem annulusY_neg (c s : ℝ) (w : ℂ) : annulusY c s (-w)= -annulusY c s w := by
  rw [annulusY,annulusRatio_neg,annulusY]
  ring

theorem annulusY_ne_zero (c s : ℝ) (w : ℂ) (hw : w∈annulusGood c s) : annulusY c s w≠0 := by
  have hratio : annulusRatio c s w≠0 := by
    intro hh; have h := hw.2; rw [hh,Complex.zero_re] at h; exact lt_irrefl _ h
  have hroot : root (annulusRatio c s w)≠0 := by
    intro hh
    apply hratio
    rw [← root_sq (annulusRatio c s w),hh]
    norm_num
  exact mul_ne_zero (pow_ne_zero _ hw.1) hroot

theorem annulus_good_neg (c s : ℝ) (w : ℂ) (hw : w∈annulusGood c s) : -w∈annulusGood c s := by
  exact ⟨neg_ne_zero.mpr hw.1,by rw [annulusRatio_neg]; exact hw.2⟩

theorem scaled_fibre_two_sheets (c s : ℝ) (w y : ℂ) (hw : w∈annulusGood c s)
    (hy : y^2=(w^2+(c:ℂ)*(s:ℂ)^2)*(w^4+(s:ℂ)^4)) :
    y=annulusY c s w ∨ y=annulusY c s (-w) := by
  rw [annulusY_neg]
  have he : y^2=(annulusY c s w)^2 := hy.trans (annulusY_actual_sq c s w hw.1).symm
  have h : (y-annulusY c s w)*(y+annulusY c s w)=0 := by linear_combination he
  rcases mul_eq_zero.mp h with h|h
  · exact Or.inl (sub_eq_zero.mp h)
  · exact Or.inr (eq_neg_of_add_eq_zero_left h)

theorem cusp_param (x y : ℂ) (hx : x≠0) (hy : y^2=x^3) :
    (y/x)^2=x ∧ (y/x)^3=y := by
  constructor
  · rw [div_pow,hy]
    field_simp [hx] <;> ring
  · rw [div_pow,show y^3=y*y^2 by ring,hy]
    field_simp [hx] <;> ring

#print axioms actual_annulus_embedding
#print axioms scaled_fibre_two_sheets
#print axioms cusp_param
end ThomasYauPrimitive
