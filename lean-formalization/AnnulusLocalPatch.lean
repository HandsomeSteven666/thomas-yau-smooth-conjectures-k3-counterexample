import AnnulusCollars
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def innerPiece (c s r : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖≤r^2 ∧ p.2^2=(p.1+(c:ℂ)*(s:ℂ)^2)*(p.1^2+(s:ℂ)^4)}
def exteriorPiece (R : ℝ) : Set (ℂ × ℂ) :=
  {p | R^2≤‖p.1‖ ∧ p.2^2=p.1^3}
def patchedLocal (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ) : Set (ℂ × ℂ) :=
  innerPiece c s r ∪ (normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R) ∪ exteriorPiece R

theorem graph_x_bounds (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (p : ℂ × ℂ) (hp : p∈normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R)
    (hr : 0≤r) (hR : 0≤R) : r^2≤‖p.1‖ ∧ ‖p.1‖≤R^2 := by
  obtain ⟨w,hw,rfl⟩ := hp
  change r^2≤‖w^2‖ ∧ ‖w^2‖≤R^2
  rw [norm_pow]
  exact ⟨by gcongr; exact hw.1,by gcongr; exact hw.2⟩

theorem patch_inner_eq (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hab : a<b) (hr : 0≤r) (hR : 0≤R)
    (hb : b<R^2) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (x y : ℂ) (hxa : ‖x‖<a) :
    (x,y)∈patchedLocal c s r R a b hc hs G ↔ y^2=(x+(c:ℂ)*(s:ℂ)^2)*(x^2+(s:ℂ)^4) := by
  constructor
  · intro hp
    rcases hp with (hi|hg)|he
    · exact hi.2
    · obtain ⟨hlo,hhi⟩ := graph_x_bounds c s r R a b hc hs G (x,y) hg hr hR
      exact (inner_collar_eq c s r R a b hc hs hG hab hr hR hsub x y hlo hhi hxa).mp hg
    · have he' := he.1
      change R^2≤‖x‖ at he'
      linarith
  · intro hy
    by_cases hx : ‖x‖≤r^2
    · exact Or.inl (Or.inl ⟨hx,hy⟩)
    · have hlo : r^2≤‖x‖ := (lt_of_not_ge hx).le
      have hhi : ‖x‖≤R^2 := by linarith
      exact Or.inl (Or.inr ((inner_collar_eq c s r R a b hc hs hG hab hr hR hsub x y hlo hhi hxa).mpr hy))

theorem patch_outer_eq (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (hab : a<b) (hr : 0<r) (hR : 0≤R)
    (ha : r^2<a) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (x y : ℂ) (hxb : b<‖x‖) :
    (x,y)∈patchedLocal c s r R a b hc hs G ↔ y^2=x^3 := by
  constructor
  · intro hp
    rcases hp with (hi|hg)|he
    · have hh := hi.1
      change ‖x‖≤r^2 at hh
      linarith
    · obtain ⟨hlo,hhi⟩ := graph_x_bounds c s r R a b hc hs G (x,y) hg hr.le hR
      exact (outer_collar_eq c s r R a b hc hs G hab hr hR hsub x y hlo hhi hxb).mp hg
    · exact he.2
  · intro hy
    by_cases hx : R^2≤‖x‖
    · exact Or.inr ⟨hx,hy⟩
    · have hlo : r^2≤‖x‖ := by linarith
      have hhi : ‖x‖≤R^2 := (lt_of_not_ge hx).le
      exact Or.inl (Or.inr ((outer_collar_eq c s r R a b hc hs G hab hr hR hsub x y hlo hhi hxb).mpr hy))

theorem patch_middle_eq (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (x y : ℂ) (hlo : r^2<‖x‖) (hhi : ‖x‖<R^2) :
    (x,y)∈patchedLocal c s r R a b hc hs G ↔
      (x,y)∈normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R := by
  constructor
  · intro hp
    rcases hp with (hi|hg)|he
    · have hh := hi.1
      change ‖x‖≤r^2 at hh
      linarith
    · exact hg
    · have hh := he.1
      change R^2≤‖x‖ at hh
      linarith
  · intro hg
    exact Or.inl (Or.inr hg)

#print axioms patch_inner_eq
#print axioms patch_outer_eq
#print axioms patch_middle_eq
end ThomasYauPrimitive
