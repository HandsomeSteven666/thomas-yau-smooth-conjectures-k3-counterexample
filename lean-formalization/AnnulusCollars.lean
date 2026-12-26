import AnnulusActualEmbed
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

theorem square_norm_mem (r R : ℝ) (hr : 0≤r) (hR : 0≤R) (w x : ℂ) (hx : w^2=x)
    (hlo : r^2≤‖x‖) (hhi : ‖x‖≤R^2) : w∈fixedAnnulus r R := by
  have he := congrArg norm hx
  rw [norm_pow] at he
  refine ⟨?_,?_⟩
  · by_contra! h
    nlinarith [norm_nonneg w,mul_pos (sub_pos.mpr h) (show 0<r+‖w‖ by linarith [norm_nonneg w])]
  · by_contra! h
    nlinarith [norm_nonneg w,mul_pos (sub_pos.mpr h) (show 0<‖w‖+R by linarith)]

theorem normSq_square_norm (w : ℂ) : Complex.normSq w=‖w^2‖ := by
  rw [norm_pow,Complex.sq_norm]

theorem inner_collar_eq (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hab : a<b)
    (hr : 0≤r) (hR : 0≤R) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (x y : ℂ) (hlo : r^2≤‖x‖) (hhi : ‖x‖≤R^2) (ha : ‖x‖<a) :
    (x,y) ∈ normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R ↔
      y^2=(x+(c:ℂ)*(s:ℂ)^2)*(x^2+(s:ℂ)^4) := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hx : w^2=x := congrArg Prod.fst he
    have hy : normalizedCutoff c s r R a b hc hs G w=y := congrArg Prod.snd he
    have hn : Complex.normSq w<a := by rw [normSq_square_norm,hx]; exact ha
    rw [normalizedCutoff_inner c s r R a b hc hs hG hab w (hsub hw) hn] at hy
    rw [← hy,annulusY_actual_sq c s w (hsub hw).1,← hx]
    ring
  · intro hy
    let w := root x
    have hx : w^2=x := root_sq x
    have hw := square_norm_mem r R hr hR w x hx hlo hhi
    have hyw : y^2=(w^2+(c:ℂ)*(s:ℂ)^2)*(w^4+(s:ℂ)^4) := by
      rw [show w^4=(w^2)^2 by ring,hx]; exact hy
    rcases scaled_fibre_two_sheets c s w y (hsub hw) hyw with hp|hm
    · refine ⟨w,hw,Prod.ext hx ?_⟩
      have hn : Complex.normSq w<a := by rw [normSq_square_norm,hx]; exact ha
      exact (normalizedCutoff_inner c s r R a b hc hs hG hab w (hsub hw) hn).trans hp.symm
    · have hneg : -w∈fixedAnnulus r R := by
        simpa [fixedAnnulus,norm_neg] using hw
      have hxneg : (-w)^2=x := by rw [neg_pow,show (-1:ℂ)^2=1 by norm_num,one_mul,hx]
      have hn : Complex.normSq (-w)<a := by rw [normSq_square_norm,hxneg]; exact ha
      exact ⟨-w,hneg,Prod.ext hxneg ((normalizedCutoff_inner c s r R a b hc hs hG hab (-w) (hsub hneg) hn).trans hm.symm)⟩

theorem outer_collar_eq (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b)
    (hr : 0<r) (hR : 0≤R) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (x y : ℂ) (hlo : r^2≤‖x‖) (hhi : ‖x‖≤R^2) (hb : b<‖x‖) :
    (x,y) ∈ normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R ↔ y^2=x^3 := by
  constructor
  · rintro ⟨w,hw,he⟩
    have hx : w^2=x := congrArg Prod.fst he
    have hy : normalizedCutoff c s r R a b hc hs G w=y := congrArg Prod.snd he
    have hn : b<Complex.normSq w := by rw [normSq_square_norm,hx]; exact hb
    rw [normalizedCutoff_outer c s r R a b hc hs G hab w (hsub hw) hn] at hy
    rw [← hy,← hx]; ring
  · intro hy
    have hx0 : x≠0 := by
      intro h; rw [h,norm_zero] at hlo; nlinarith
    obtain ⟨hx,hyw⟩ := cusp_param x y hx0 hy
    have hw := square_norm_mem r R hr.le hR (y/x) x hx hlo hhi
    have hn : b<Complex.normSq (y/x) := by rw [normSq_square_norm,hx]; exact hb
    exact ⟨y/x,hw,Prod.ext hx ((normalizedCutoff_outer c s r R a b hc hs G hab (y/x) (hsub hw) hn).trans hyw)⟩

#print axioms inner_collar_eq
#print axioms outer_collar_eq
end ThomasYauPrimitive
