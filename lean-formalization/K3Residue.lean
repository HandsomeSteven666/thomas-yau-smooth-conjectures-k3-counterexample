import Mathlib.Data.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

noncomputable section
namespace ThomasYauK3Residue

-- Actual coordinate tangent vectors in (t,x,y) on affine Weierstrass.
abbrev V := ℂ × ℂ × ℂ
def tangent (x y db : ℂ) (v : V) : Prop :=
  2*y*v.2.2-3*x^2*v.2.1-db*v.1=0

def dtx (v w : V) : ℂ := v.1*w.2.1-w.1*v.2.1
def dty (v w : V) : ℂ := v.1*w.2.2-w.1*v.2.2
def dxy (v w : V) : ℂ := v.2.1*w.2.2-w.2.1*v.2.2

def omegaY (y : ℂ) (v w : V) := dtx v w/(2*y)
def omegaX (x : ℂ) (v w : V) := dty v w/(3*x^2)
def omegaT (db : ℂ) (v w : V) := -dxy v w/db

theorem tangent_minors (x y db : ℂ) (v w : V) (hv : tangent x y db v) (hw : tangent x y db w) :
    (2*y*dty v w=3*x^2*dtx v w) ∧
    (2*y*dxy v w= -db*dtx v w) ∧
    (3*x^2*dxy v w= -db*dty v w) := by
  unfold tangent at hv hw
  unfold dtx dty dxy
  refine ⟨?_,?_,?_⟩
  · linear_combination v.1*hw-w.1*hv
  · linear_combination v.2.1*hw-w.2.1*hv
  · linear_combination v.2.2*hw-w.2.2*hv

theorem residue_YX (x y db : ℂ) (v w : V) (hv : tangent x y db v) (hw : tangent x y db w)
    (hx : x≠0) (hy : y≠0) : omegaY y v w=omegaX x v w := by
  unfold omegaY omegaX
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hy) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx))).mpr
  linear_combination -(tangent_minors x y db v w hv hw).1

theorem residue_YT (x y db : ℂ) (v w : V) (hv : tangent x y db v) (hw : tangent x y db w)
    (hy : y≠0) (hb : db≠0) : omegaY y v w=omegaT db v w := by
  unfold omegaY omegaT
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hy) hb).mpr
  linear_combination (tangent_minors x y db v w hv hw).2.1

theorem residue_XT (x y db : ℂ) (v w : V) (hv : tangent x y db v) (hw : tangent x y db w)
    (hx : x≠0) (hb : db≠0) : omegaX x v w=omegaT db v w := by
  unfold omegaX omegaT
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) (pow_ne_zero 2 hx)) hb).mpr
  linear_combination (tangent_minors x y db v w hv hw).2.2

-- On each nonzero partial-derivative chart choose two actual tangent vectors
-- for which the residue does not vanish.
theorem residueY_nonvanishing (x y db : ℂ) (hy : y≠0) :
    ∃ v w : V, tangent x y db v ∧ tangent x y db w ∧ omegaY y v w≠0 := by
  refine ⟨(1,0,db/(2*y)),(0,1,3*x^2/(2*y)),?_,?_,?_⟩
  · unfold tangent
    simp
    field_simp
  · unfold tangent
    simp
    field_simp
  · simp [omegaY,dtx,hy]

theorem residueX_nonvanishing (x y db : ℂ) (hx : x≠0) :
    ∃ v w : V, tangent x y db v ∧ tangent x y db w ∧ omegaX x v w≠0 := by
  refine ⟨(1,-db/(3*x^2),0),(0,2*y/(3*x^2),1),?_,?_,?_⟩
  · unfold tangent
    simp
    field_simp
  · unfold tangent
    simp
    field_simp
  · simp [omegaX,dty,hx]

theorem residueT_nonvanishing (x y db : ℂ) (hb : db≠0) :
    ∃ v w : V, tangent x y db v ∧ tangent x y db w ∧ omegaT db v w≠0 := by
  refine ⟨(-3*x^2/db,1,0),(2*y/db,0,1),?_,?_,?_⟩
  · unfold tangent
    simp
    field_simp <;> ring
  · unfold tangent
    simp
    field_simp <;> ring
  · simp [omegaT,dxy,hb]

-- Actual base inversion s=1/t, weighted x'=s^4*x, y'=s^6*y.
-- dt=-s^-2 ds and hence ds∧dx'/(2y') = -dt∧dx/(2y).
def baseChange (s x y : ℂ) (v : V) : V :=
  (-s^2*v.1,s^4*v.2.1+4*s^3*x*(-s^2*v.1),
      s^6*v.2.2+6*s^5*y*(-s^2*v.1))

theorem residue_base_transition (s x y : ℂ) (hs : s≠0) (hy : y≠0) (v w : V) :
    omegaY (s^6*y) (baseChange s x y v) (baseChange s x y w)= -omegaY y v w := by
  unfold omegaY dtx baseChange
  field_simp
  ring

-- Projective chart Y≠0 with z=X/Y and w=W/Y, equation w=z³+b*w³.
def infinityTangent (z w b db : ℂ) (v : V) : Prop :=
  (1-3*b*w^2)*v.2.2-3*z^2*v.2.1-db*w^3*v.1=0

-- Actual projective infinity chart change into W≠0:
-- x=z/w, y=1/w and derivative by quotient rule.
def infinityChange (z w : ℂ) (v : V) : V :=
  (v.1,(w*v.2.1-z*v.2.2)/w^2,-v.2.2/w^2)

def omegaInfinity (b w : ℂ) (v u : V) : ℂ :=
  -dtx v u/(1-3*b*w^2)

theorem residue_infinity_transition (z w b db : ℂ) (h : w=z^3+b*w^3)
    (hw : w≠0) (hD : 1-3*b*w^2≠0) (v u : V)
    (hv : infinityTangent z w b db v) (hu : infinityTangent z w b db u) :
    omegaY (1/w) (infinityChange z w v) (infinityChange z w u) =
      omegaInfinity b w v u := by
  have hform : omegaY (1/w) (infinityChange z w v) (infinityChange z w u) =
      (w*dtx v u-z*dty v u)/(2*w) := by
    unfold omegaY dtx dty infinityChange
    field_simp
    ring
  have hm : (1-3*b*w^2)*dty v u=3*z^2*dtx v u := by
    unfold dty dtx
    unfold infinityTangent at hv hu
    linear_combination v.1*hu-u.1*hv
  rw [hform]
  unfold omegaInfinity
  apply (div_eq_div_iff (mul_ne_zero (by norm_num) hw) hD).mpr
  linear_combination -z*hm+3*dtx v u*h

theorem omega_infinity_at_section (b : ℂ) (v u : V) :
    omegaInfinity b 0 v u= -dtx v u := by simp [omegaInfinity]

end ThomasYauK3Residue
end
#print axioms ThomasYauK3Residue.residue_YX
#print axioms ThomasYauK3Residue.residue_YT
#print axioms ThomasYauK3Residue.residue_XT
#print axioms ThomasYauK3Residue.residueY_nonvanishing
#print axioms ThomasYauK3Residue.residueX_nonvanishing
#print axioms ThomasYauK3Residue.residueT_nonvanishing
#print axioms ThomasYauK3Residue.residue_base_transition
#print axioms ThomasYauK3Residue.residue_infinity_transition
#print axioms ThomasYauK3Residue.omega_infinity_at_section

noncomputable section
namespace ThomasYauK3Residue

theorem infinity_change_preserves_tangent (z w b db : ℂ) (h : w=z^3+b*w^3) (hw : w≠0)
    (v : V) (hv : infinityTangent z w b db v) :
    tangent (z/w) (1/w) db (infinityChange z w v) := by
  unfold tangent infinityChange
  unfold infinityTangent at hv
  have hp : -2*w*v.2.2 -3*z^2*w*v.2.1+3*z^3*v.2.2-db*w^4*v.1=0 := by
    linear_combination w*hv-3*v.2.2*h
  field_simp
  linear_combination w^3*hp

theorem infinity_residue_nonzero_at_section (b db : ℂ) :
    ∃ v u : V, infinityTangent 0 0 b db v ∧ infinityTangent 0 0 b db u ∧
      omegaInfinity b 0 v u ≠ 0 := by
  refine ⟨(1,0,0),(0,1,0),?_,?_,?_⟩ <;> simp [infinityTangent,omegaInfinity,dtx]

end ThomasYauK3Residue
end
#print axioms ThomasYauK3Residue.infinity_change_preserves_tangent
#print axioms ThomasYauK3Residue.infinity_residue_nonzero_at_section
