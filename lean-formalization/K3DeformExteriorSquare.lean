import K3DeformNondegenerate
noncomputable section
open ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

def wedge4 (A B : H→H→ℂ) (u v w x : H) : ℂ :=
  A u v*B w x-A u w*B v x+A u x*B v w+
  A w x*B u v-A v x*B u w+A v w*B u x

theorem wedge4_comm (A B : H→H→ℂ) (u v w x : H) : wedge4 A B u v w x=wedge4 B A u v w x := by
  unfold wedge4; ring

theorem wedge4_add_left (A B C : H→H→ℂ) (u v w x : H) :
    wedge4 (fun a b=>A a b+B a b) C u v w x=wedge4 A C u v w x+wedge4 B C u v w x := by unfold wedge4; ring
theorem wedge4_add_right (A B C : H→H→ℂ) (u v w x : H) :
    wedge4 A (fun a b=>B a b+C a b) u v w x=wedge4 A B u v w x+wedge4 A C u v w x := by unfold wedge4; ring

theorem area_as_complex (a b : ℂ) :
    (area a b:ℂ)=(-Complex.I/2)*(star a*b-star b*a) := by
  apply Complex.ext <;> simp [area,Complex.mul_re,Complex.mul_im] <;> ring

-- Pure (2,0) determinant against the real pullback of the base area:
-- type (3,1) vanishes in dimension two, proved by exact Plücker algebra.
theorem wedge_base_zero (c : ℂ) (r : ℝ) (L : H→L[ℂ]ℂ) (u v w x : H) :
    wedge4 (fun a b=>c*wedge a b) (fun a b=>((r*area (L a) (L b):ℝ):ℂ)) u v w x=0 := by
  unfold wedge4
  push_cast
  simp only [area_as_complex]
  -- Expand complex-linear L but leave its conjugates as independent scalars.
  let A := L (1,0)
  let B := L (0,1)
  have hL (y : H) : L y=y.1*A+y.2*B := pair_linear_scalar_expand L y
  -- avoid rewriting inside star; the resulting complex conjugate terms are
  -- still arbitrary ring variables and cancel.
  conv => lhs; rw [hL u,hL v,hL w,hL x]
  unfold wedge
  ring

theorem wedge_base_self_zero (r : ℝ) (L : H→L[ℂ]ℂ) (u v w x : H) :
    wedge4 (fun a b=>((r*area (L a) (L b):ℝ):ℂ)) (fun a b=>((r*area (L a) (L b):ℝ):ℂ)) u v w x=0 := by
  unfold wedge4
  push_cast
  simp only [area_as_complex]
  ring

theorem wedge_holomorphic_self_zero (c : ℂ) (u v w x : H) :
    wedge4 (fun a b=>c*wedge a b) (fun a b=>c*wedge a b) u v w x=0 := by
  unfold wedge4 wedge
  ring

theorem deformedOmega_square_zero (k : ℂ) (p : Packet) (z u v w x : H) :
    wedge4 (deformedOmega k p z) (deformedOmega k p z) u v w x=0 := by
  have h (a b : H) : deformedOmega k p z a b=coefficient k p z*wedge a b+
      (((Real.sqrt 3*density p.kind (packetBaseCoord p z))*area (packetBaseD p z a) (packetBaseD p z b):ℝ):ℂ) := by
    unfold deformedOmega
    rw [packetOmega_coefficient,packetBeta_formula,mul_assoc]
  have he := funext (fun a=>funext (h a))
  rw [he,wedge4_add_left,wedge4_add_right,wedge4_add_right,wedge_holomorphic_self_zero,
    wedge_base_zero,wedge4_comm (fun a b=>(((Real.sqrt 3*density p.kind (packetBaseCoord p z))*area (packetBaseD p z a) (packetBaseD p z b):ℝ):ℂ)),wedge_base_zero,wedge_base_self_zero]
  ring

#print axioms wedge_base_zero
#print axioms wedge_base_self_zero
#print axioms deformedOmega_square_zero
end ThomasYauDeform
