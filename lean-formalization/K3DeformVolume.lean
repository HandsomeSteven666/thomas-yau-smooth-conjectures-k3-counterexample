import K3DeformExteriorSquare
noncomputable section
open ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

theorem star_wedge4 (A B : H→H→ℂ) (u v w x : H) :
    star (wedge4 A B u v w x)=wedge4 (fun a b=>star (A a b)) (fun a b=>star (B a b)) u v w x := by
  simp [wedge4,map_add,map_sub,map_mul]

theorem wedge_base_conj_zero (c : ℂ) (r : ℝ) (L : H→L[ℂ]ℂ) (u v w x : H) :
    wedge4 (fun a b=>star (c*wedge a b)) (fun a b=>((r*area (L a) (L b):ℝ):ℂ)) u v w x=0 := by
  have hh := congrArg star (wedge_base_zero c r L u v w x)
  rw [star_wedge4] at hh
  simpa using hh

def conjForm (A : H→H→ℂ) : H→H→ℂ := fun a b=>star (A a b)

theorem deformed_volume_unchanged (k : ℂ) (p : Packet) (z u v w x : H) :
    wedge4 (deformedOmega k p z) (conjForm (deformedOmega k p z)) u v w x =
    wedge4 (packetOmega k p z) (conjForm (packetOmega k p z)) u v w x := by
  let A : H→H→ℂ := fun a b=>coefficient k p z*wedge a b
  let B : H→H→ℂ := fun a b=>(((Real.sqrt 3*density p.kind (packetBaseCoord p z))*area (packetBaseD p z a) (packetBaseD p z b):ℝ):ℂ)
  have hA : packetOmega k p z=A := funext (fun a=>funext (packetOmega_coefficient k p z a))
  have hAB : deformedOmega k p z=(fun a b=>A a b+B a b) := by
    funext a b
    unfold deformedOmega
    rw [packetOmega_coefficient,packetBeta_formula,←mul_assoc]
  have hconj : conjForm (fun a b=>A a b+B a b) = fun a b=>conjForm A a b+B a b := by
    funext a b
    simp [conjForm,B,map_add]
  rw [hA,hAB,hconj,wedge4_add_left,wedge4_add_right,wedge4_add_right]
  have h1 : wedge4 A B u v w x=0 := wedge_base_zero _ _ _ _ _ _ _
  have h2 : wedge4 B (conjForm A) u v w x=0 := by
    rw [wedge4_comm]
    exact wedge_base_conj_zero _ _ _ _ _ _ _
  have h3 : wedge4 B B u v w x=0 := wedge_base_self_zero _ _ _ _ _ _
  rw [h1,h2,h3,add_zero,add_zero,add_zero]

theorem standard_volume_positive (c : ℂ) (hc : c≠0) :
    0<(wedge4 (fun a b=>c*wedge a b) (conjForm (fun a b=>c*wedge a b))
      (1,0) (Complex.I,0) (0,1) (0,Complex.I)).re := by
  have hh : wedge4 (fun a b=>c*wedge a b) (conjForm (fun a b=>c*wedge a b))
      (1,0) (Complex.I,0) (0,1) (0,Complex.I)= (4*Complex.normSq c:ℝ) := by
    apply Complex.ext <;> simp [wedge4,conjForm,wedge,Complex.mul_re,Complex.mul_im,Complex.normSq_apply] <;> ring
  rw [hh,Complex.ofReal_re]
  exact mul_pos (by norm_num) (Complex.normSq_pos.mpr hc)

theorem deformed_volume_positive (k : ℂ) (hk : k≠0) (p : Packet) (z : H) (hz : z∈p.B) :
    0<(wedge4 (deformedOmega k p z) (conjForm (deformedOmega k p z))
      (1,0) (Complex.I,0) (0,1) (0,Complex.I)).re := by
  rw [deformed_volume_unchanged]
  have hA : packetOmega k p z=fun a b=>coefficient k p z*wedge a b := funext (fun a=>funext (packetOmega_coefficient k p z a))
  rw [hA]
  exact standard_volume_positive _ (coefficient_ne_zero k hk p z hz)

#print axioms deformed_volume_unchanged
#print axioms deformed_volume_positive
end ThomasYauDeform
