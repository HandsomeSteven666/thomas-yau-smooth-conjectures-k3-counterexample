import EllipticCompactOrientation
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def triangleSimplex : Set (ℝ × ℝ) := {p | 0≤p.1 ∧ 0≤p.2 ∧ p.1+p.2≤1}
def branchTriangle (c s : ℝ) : Set ℂ :=
  {x | -(c*s^2)≤x.re ∧ x.re≤0 ∧ |x.im|≤s^2+x.re/c}
def triangleParam (c s : ℝ) (p : ℝ × ℝ) : ℂ :=
  ⟨c*s^2*(p.1+p.2-1),s^2*(p.1-p.2)⟩
def triangleInverse (c s : ℝ) (x : ℂ) : ℝ × ℝ :=
  ((1+x.re/(c*s^2)+x.im/s^2)/2,(1+x.re/(c*s^2)-x.im/s^2)/2)

theorem triangleParam_mem (c s : ℝ) (hc : 0<c) (hs : s≠0) (p : ℝ × ℝ) (hp : p∈triangleSimplex) :
    triangleParam c s p∈branchTriangle c s := by
  have hss : 0<s^2 := sq_pos_of_ne_zero hs
  obtain ⟨h1,h2,h3⟩ := hp
  change -(c*s^2)≤c*s^2*(p.1+p.2-1) ∧ c*s^2*(p.1+p.2-1)≤0 ∧
    |s^2*(p.1-p.2)|≤s^2+c*s^2*(p.1+p.2-1)/c
  refine ⟨by nlinarith [mul_nonneg (mul_pos hc hss).le (add_nonneg h1 h2)],
    mul_nonpos_of_nonneg_of_nonpos (mul_pos hc hss).le (sub_nonpos.mpr h3),?_⟩
  rw [show c*s^2*(p.1+p.2-1)/c=s^2*(p.1+p.2-1) by field_simp [hc.ne'] <;> ring]
  rw [abs_le]
  constructor <;> nlinarith [mul_nonneg hss.le h1,mul_nonneg hss.le h2]

theorem triangleInverse_mem (c s : ℝ) (hc : 0<c) (hs : s≠0) (x : ℂ) (hx : x∈branchTriangle c s) :
    triangleInverse c s x∈triangleSimplex := by
  have hss : 0<s^2 := sq_pos_of_ne_zero hs
  obtain ⟨h1,h2,h3⟩ := hx
  have hl := (abs_le.mp h3).1
  have hu := (abs_le.mp h3).2
  have ha : 0≤1+x.re/(c*s^2)+x.im/s^2 := by
    apply (le_of_mul_le_mul_right ?_ hss)
    rw [zero_mul,show (1+x.re/(c*s^2)+x.im/s^2)*s^2=s^2+x.re/c+x.im by field_simp [hc.ne',hs] <;> ring]
    linarith
  have hb : 0≤1+x.re/(c*s^2)-x.im/s^2 := by
    apply (le_of_mul_le_mul_right ?_ hss)
    rw [zero_mul,show (1+x.re/(c*s^2)-x.im/s^2)*s^2=s^2+x.re/c-x.im by field_simp [hc.ne',hs] <;> ring]
    linarith
  exact ⟨by dsimp [triangleInverse]; positivity,by dsimp [triangleInverse]; positivity,
    by dsimp [triangleInverse]; linarith [div_nonpos_of_nonpos_of_nonneg h2 (mul_pos hc hss).le]⟩

def triangleHomeo (c s : ℝ) (hc : 0<c) (hs : s≠0) : triangleSimplex ≃ₜ branchTriangle c s where
  toFun p := ⟨triangleParam c s p.val,triangleParam_mem c s hc hs p.val p.property⟩
  invFun x := ⟨triangleInverse c s x.val,triangleInverse_mem c s hc hs x.val x.property⟩
  left_inv p := by
    apply Subtype.ext; apply Prod.ext <;> simp [triangleInverse,triangleParam] <;> field_simp [hc.ne',hs] <;> ring
  right_inv x := by
    apply Subtype.ext; apply Complex.ext <;> simp [triangleInverse,triangleParam] <;> field_simp [hc.ne',hs] <;> ring
  continuous_toFun := (show Continuous (fun p : triangleSimplex => triangleParam c s p.val) by
    change Continuous (fun p : triangleSimplex => Complex.equivRealProdCLM.symm (c*s^2*(p.val.1+p.val.2-1),s^2*(p.val.1-p.val.2)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)).subtype_mk _
  continuous_invFun := (show Continuous (fun x : branchTriangle c s => triangleInverse c s x.val) by unfold triangleInverse; fun_prop).subtype_mk _

def triangleRoot (c s : ℝ) (x : ℂ) : ℂ :=
  root (x+(c:ℂ)*(s:ℂ)^2)*root (Complex.I*(x-Complex.I*(s:ℂ)^2))*
    root (-Complex.I*(x+Complex.I*(s:ℂ)^2))

theorem triangleRoot_sq (c s : ℝ) (x : ℂ) : triangleRoot c s x^2=scaledQ c s x := by
  unfold triangleRoot scaledQ
  rw [mul_pow,mul_pow,root_sq,root_sq,root_sq]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem triangleRoot_cont (c s : ℝ) (hc : 0<c) : ContinuousOn (triangleRoot c s) (branchTriangle c s) := by
  intro x hx
  obtain ⟨h1,h2,h3⟩ := hx
  have hI : x.im≤s^2 := (le_abs_self _).trans (h3.trans (by linarith [div_nonpos_of_nonpos_of_nonneg h2 hc.le]))
  have hJ : -s^2≤x.im := by linarith [neg_abs_le x.im,h3,div_nonpos_of_nonpos_of_nonneg h2 hc.le]
  have hA : 0≤(x+(c:ℂ)*(s:ℂ)^2).re := by simp [Complex.add_re,Complex.mul_re, pow_two]; linarith
  have hB : 0≤(Complex.I*(x-Complex.I*(s:ℂ)^2)).re := by simp [Complex.mul_re,Complex.sub_im, pow_two, pow_two]; linarith
  have hC : 0≤(-Complex.I*(x+Complex.I*(s:ℂ)^2)).re := by simp [Complex.mul_re,Complex.add_im, pow_two, pow_two]; linarith
  have hA' : ContinuousAt (fun z : ℂ => root (z+(c:ℂ)*(s:ℂ)^2)) x :=
    ContinuousAt.comp' (f := fun z : ℂ => z+(c:ℂ)*(s:ℂ)^2) (g := root)
      (root_cont_at (Or.inl hA)) (by fun_prop)
  have hB' : ContinuousAt (fun z : ℂ => root (Complex.I*(z-Complex.I*(s:ℂ)^2))) x :=
    ContinuousAt.comp' (f := fun z : ℂ => Complex.I*(z-Complex.I*(s:ℂ)^2)) (g := root)
      (root_cont_at (Or.inl hB)) (by fun_prop)
  have hC' : ContinuousAt (fun z : ℂ => root (-Complex.I*(z+Complex.I*(s:ℂ)^2))) x :=
    ContinuousAt.comp' (f := fun z : ℂ => -Complex.I*(z+Complex.I*(s:ℂ)^2)) (g := root)
      (root_cont_at (Or.inl hC)) (by fun_prop)
  exact ((hA'.mul hB').mul hC').continuousWithinAt

#print axioms triangleHomeo
#print axioms triangleRoot_sq
#print axioms triangleRoot_cont
end ThomasYauInner
