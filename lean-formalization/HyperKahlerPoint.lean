import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

noncomputable section
namespace ThomasYauHK
-- An actual orthonormal quaternionic frame of real dimension four:
-- basis (1,i,j,k), left multiplication by i,j,k.
abbrev V := ℝ × ℝ × ℝ × ℝ
def dot (x y : V) : ℝ := x.1*y.1+x.2.1*y.2.1+x.2.2.1*y.2.2.1+x.2.2.2*y.2.2.2
def I (x : V) : V := (-x.2.1,x.1,-x.2.2.2,x.2.2.1)
def J (x : V) : V := (-x.2.2.1,x.2.2.2,x.1,-x.2.1)
def K (x : V) : V := (-x.2.2.2,-x.2.2.1,x.2.1,x.1)
def scale (a : ℝ) (x : V) : V := (a*x.1,a*x.2.1,a*x.2.2.1,a*x.2.2.2)
def plus (x y : V) : V := (x.1+y.1,x.2.1+y.2.1,x.2.2.1+y.2.2.1,x.2.2.2+y.2.2.2)
def omegaI (x y : V) := dot (I x) y
def omegaJ (x y : V) := dot (J x) y
def omegaK (x y : V) := dot (K x) y
def Jangle (a : ℝ) (x : V) := plus (scale (Real.cos a) (J x)) (scale (Real.sin a) (K x))
def Qangle (a : ℝ) (x : V) := plus (scale (-Real.sin a) (J x)) (scale (Real.cos a) (K x))
def nu (a : ℝ) (x y : V) := dot (Qangle a x) y

theorem quaternion_identities (x : V) :
    I (J x)=K x ∧ K (J x)=scale (-1) (I x) ∧
      I (I x)=scale (-1) x ∧ J (J x)=scale (-1) x ∧ K (K x)=scale (-1) x := by
  rcases x with ⟨a,b,c,d⟩
  simp [I,J,K,scale]

theorem positive_dot (x : V) (hx : x≠(0,0,0,0)) : 0<dot x x := by
  rcases x with ⟨a,b,c,d⟩
  simp [dot] at *
  by_contra H
  push_neg at H
  have ha : a=0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hb : b=0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hc : c=0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hd : d=0 := by nlinarith [sq_nonneg a,sq_nonneg b,sq_nonneg c,sq_nonneg d]
  exact hx ha hb hc hd

theorem omegaJ_Jangle (a : ℝ) (x : V) :
    omegaJ x (Jangle a x)=Real.cos a*dot x x := by
  rcases x with ⟨p,q,r,s⟩
  unfold omegaJ Jangle dot J K plus scale
  ring

theorem nu_Jangle (a : ℝ) (x : V) : nu a x (Jangle a x)=0 := by
  rcases x with ⟨p,q,r,s⟩
  unfold nu Qangle Jangle dot J K plus scale
  ring

theorem rotated_compatible (a : ℝ) (x : V) :
    Real.cos a*omegaJ x (Jangle a x)+Real.sin a*omegaK x (Jangle a x)=dot x x := by
  have ht := Real.sin_sq_add_cos_sq a
  rcases x with ⟨p,q,r,s⟩
  unfold omegaJ omegaK Jangle dot J K plus scale
  linear_combination (p*p+q*q+r*r+s*s)*ht

theorem tame (a : ℝ) (x : V) (ha : a∈Set.Ioo (-(Real.pi/2)) (Real.pi/2))
    (hx : x≠(0,0,0,0)) : 0<omegaJ x (Jangle a x) := by
  rw [omegaJ_Jangle]
  exact mul_pos (Real.cos_pos_of_mem_Ioo ha) (positive_dot x hx)

def Omega (x y : V) : ℂ := (omegaI x y:ℂ)-Complex.I*(omegaK x y:ℂ)

theorem holomorphic_Omega (x y : V) : Omega (J x) y=Complex.I*Omega x y := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  apply Complex.ext <;> simp [Omega,omegaI,omegaK,dot,I,J,K,Complex.mul_re,Complex.mul_im] <;> ring

-- Exact quaternionic Wirtinger identity; in particular equality for an
-- orthonormal pair forces the I-complex direction.
theorem quaternionic_lagrange (x y : V) :
    dot x x*dot y y=(dot x y)^2+(omegaI x y)^2+(omegaJ x y)^2+(omegaK x y)^2 := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  unfold omegaI omegaJ omegaK dot I J K
  ring

theorem wirtinger_unit (x y : V) (hx : dot x x=1) (hy : dot y y=1) : omegaI x y≤1 := by
  have h := quaternionic_lagrange x y
  rw [hx,hy] at h
  nlinarith [sq_nonneg (dot x y),sq_nonneg (omegaJ x y),sq_nonneg (omegaK x y)]

theorem calibrated_pair_I (x y : V) (hx : dot x x=1) (hy : dot y y=1)
    (hI : omegaI x y=1) : y=I x := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨e,f,g,h⟩
  simp [dot,omegaI,I] at hx hy hI
  have hz : (e+b)^2+(f-a)^2+(g+d)^2+(h-c)^2=0 := by nlinarith
  have h₁ : e= -b := by nlinarith [sq_nonneg (e+b),sq_nonneg (f-a),sq_nonneg (g+d),sq_nonneg (h-c)]
  have h₂ : f=a := by nlinarith [sq_nonneg (e+b),sq_nonneg (f-a),sq_nonneg (g+d),sq_nonneg (h-c)]
  have h₃ : g= -d := by nlinarith [sq_nonneg (e+b),sq_nonneg (f-a),sq_nonneg (g+d),sq_nonneg (h-c)]
  have h₄ : h=c := by nlinarith [sq_nonneg (e+b),sq_nonneg (f-a),sq_nonneg (g+d),sq_nonneg (h-c)]
  simp [I,h₁,h₂,h₃,h₄]

-- Actual cusp normalization map has zero derivative at preimage of cusp.
theorem cusp_normalization_stationary :
    HasDerivAt (fun z : ℂ => z^2) 0 0 ∧ HasDerivAt (fun z : ℂ => z^3) 0 0 := by
  constructor
  · simpa using ((hasDerivAt_id (0:ℂ)).pow 2)
  · simpa using ((hasDerivAt_id (0:ℂ)).pow 3)

end ThomasYauHK
end
#print axioms ThomasYauHK.quaternion_identities
#print axioms ThomasYauHK.omegaJ_Jangle
#print axioms ThomasYauHK.nu_Jangle
#print axioms ThomasYauHK.rotated_compatible
#print axioms ThomasYauHK.tame
#print axioms ThomasYauHK.holomorphic_Omega
#print axioms ThomasYauHK.calibrated_pair_I
#print axioms ThomasYauHK.cusp_normalization_stationary

noncomputable section
namespace ThomasYauHK
-- The actual initial Weierstrass affine equation y² = x³+b(t).
-- If b has a simple zero, the vertical singular point is not a singular
-- point of the total surface: derivative in t is nonzero.
theorem affine_cusp_total_gradient (x y b db : ℂ)
    (h : y^2=x^3+b) (hb : b=0 → db≠0) :
    y≠0 ∨ x≠0 ∨ db≠0 := by
  by_cases hy : y=0
  · by_cases hx : x=0
    · right; right
      apply hb
      simpa [hx,hy] using h.symm
    · exact Or.inr (Or.inl hx)
  · exact Or.inl hy

-- Projective Weierstrass homogeneous equation at infinity W=0, Y≠0:
-- ∂/∂W of Y²W-X³-bW³ equals Y², hence nonzero.
theorem infinity_derivative (Y X b : ℂ) (hY : Y≠0) :
    ∃ D : ℂ, D≠0 ∧ HasDerivAt (fun W : ℂ => Y^2*W-X^3-b*W^3) D 0 := by
  refine ⟨Y^2,pow_ne_zero 2 hY,?_⟩
  have hd := ((hasDerivAt_id (0:ℂ)).const_mul (Y^2)).sub (hasDerivAt_const (0:ℂ) (X^3))
  have he := ((hasDerivAt_id (0:ℂ)).pow 3).const_mul b
  simpa using hd.sub he

end ThomasYauHK
end
#print axioms ThomasYauHK.affine_cusp_total_gradient
#print axioms ThomasYauHK.infinity_derivative

noncomputable section
namespace ThomasYauHK

theorem I_complex_line_calibration (x : V) :
    omegaI x (I x)=dot x x ∧ omegaJ x (I x)=0 ∧ omegaK x (I x)=0 := by
  rcases x with ⟨a,b,c,d⟩
  unfold omegaI omegaJ omegaK dot I J K
  constructor
  · ring
  · constructor <;> ring

theorem calibrated_omega_real (x : V) :
    Omega x (I x)=(dot x x:ℂ) := by
  obtain ⟨hI,_,hK⟩ := I_complex_line_calibration x
  simp [Omega,hI,hK]

end ThomasYauHK
end
#print axioms ThomasYauHK.I_complex_line_calibration
#print axioms ThomasYauHK.calibrated_omega_real
#print axioms ThomasYauHK.quaternionic_lagrange
