import K3ResidueGlue
noncomputable section
open Set Topology ThomasYauK3IFT
namespace ThomasYauResidueTransition

theorem row_tangent_partner (a b c : ℂ) (n v : E)
    (hn : row a b c n=1) (hv : row a b c v=0) (hv0 : v≠0) :
    ∃ w : E, row a b c w=0 ∧ vol n v w≠0 := by
  have hcoeff : a≠0 ∨ b≠0 ∨ c≠0 := by
    by_contra hh
    push_neg at hh
    simp [row,hh.1,hh.2.1,hh.2.2] at hn
  rcases hcoeff with ha|hb|hc
  · let n' : E := (a⁻¹,0,0)
    have hnorm : row a b c n'=1 := by simp [row,n',ha]
    by_cases h2 : v.2.1=0
    · have h3 : v.2.2≠0 := by
        intro h3
        have h1 : v.1=0 := by
          simpa [row,h2,h3,ha] using hv
        exact hv0 (Prod.ext h1 (Prod.ext h2 h3))
      let w : E := (-b/a,1,0)
      have hw : row a b c w=0 := by unfold row w; dsimp; field_simp [ha]; ring
      refine ⟨w,hw,?_⟩
      rw [row_normal_independent a b c n n' v w hn hnorm hv hw]
      simp [vol,n',w,h3,ha]
    · let w : E := (-c/a,0,1)
      have hw : row a b c w=0 := by unfold row w; dsimp; field_simp [ha]; ring
      refine ⟨w,hw,?_⟩
      rw [row_normal_independent a b c n n' v w hn hnorm hv hw]
      simp [vol,n',w,h2,ha]
  · let n' : E := (0,b⁻¹,0)
    have hnorm : row a b c n'=1 := by simp [row,n',hb]
    by_cases h1 : v.1=0
    · have h3 : v.2.2≠0 := by
        intro h3
        have h2 : v.2.1=0 := by simpa [row,h1,h3,hb] using hv
        exact hv0 (Prod.ext h1 (Prod.ext h2 h3))
      let w : E := (1,-a/b,0)
      have hw : row a b c w=0 := by unfold row w; dsimp; field_simp [hb]; ring
      refine ⟨w,hw,?_⟩
      rw [row_normal_independent a b c n n' v w hn hnorm hv hw]
      simp [vol,n',w,h3,hb]
    · let w : E := (0,-c/b,1)
      have hw : row a b c w=0 := by unfold row w; dsimp; field_simp [hb]; ring
      refine ⟨w,hw,?_⟩
      rw [row_normal_independent a b c n n' v w hn hnorm hv hw]
      simp [vol,n',w,h1,hb]
  · let n' : E := (0,0,c⁻¹)
    have hnorm : row a b c n'=1 := by simp [row,n',hc]
    by_cases h1 : v.1=0
    · have h2 : v.2.1≠0 := by
        intro h2
        have h3 : v.2.2=0 := by simpa [row,h1,h2,hc] using hv
        exact hv0 (Prod.ext h1 (Prod.ext h2 h3))
      let w : E := (1,0,-a/c)
      have hw : row a b c w=0 := by unfold row w; dsimp; field_simp [hc]; ring
      refine ⟨w,hw,?_⟩
      rw [row_normal_independent a b c n n' v w hn hnorm hv hw]
      simp [vol,n',w,h2,hc]
    · let w : E := (0,1,-b/c)
      have hw : row a b c w=0 := by unfold row w; dsimp; field_simp [hc]; ring
      refine ⟨w,hw,?_⟩
      rw [row_normal_independent a b c n n' v w hn hnorm hv hw]
      simp [vol,n',w,h1,hc]

theorem W_nondegenerate (p v : E) (hp : fW p=0) (hv : dW p v=0) (hv0 : v≠0) :
    ∃ w, dW p w=0 ∧ resW p v w≠0 := by
  have hn := normal_range _ (W_regular p hp)
  simp only [dW_row] at hn hv
  obtain ⟨w,hw,hnz⟩ := row_tangent_partner _ _ _ (normal (dW p)) v hn hv hv0
  exact ⟨w,by rwa [dW_row],hnz⟩

theorem Y_nondegenerate (p v : E) (hp : fY p=0) (hv : dY p v=0) (hv0 : v≠0) :
    ∃ w, dY p w=0 ∧ resY p v w≠0 := by
  have hn := normal_range _ (Y_regular p hp)
  simp only [dY_row] at hn hv
  obtain ⟨w,hw,hnz⟩ := row_tangent_partner _ _ _ (normal (dY p)) v hn hv hv0
  exact ⟨w,by rwa [dY_row],hnz⟩

theorem vol_smul_last (z : ℂ) (n v w : E) : vol n v (z • w)=z*vol n v w := by
  simp [vol]; ring

theorem W_real_nondegenerate (k : ℂ) (hk : k≠0) (p v : E) (hp : fW p=0) (hv : dW p v=0) (hv0 : v≠0) :
    ∃ w, dW p w=0 ∧ (k*resW p v w).re≠0 := by
  obtain ⟨w,hw,h⟩ := W_nondegenerate p v hp hv hv0
  let z := (k*resW p v w)⁻¹
  refine ⟨z • w,by simp [map_smul,hw],?_⟩
  have hn : k*resW p v (z • w)=1 := by
    unfold resW
    rw [vol_smul_last]
    change k*(z*resW p v w)=1
    rw [mul_left_comm]
    exact inv_mul_cancel₀ (mul_ne_zero hk h)
  rw [hn]
  norm_num

theorem Y_real_nondegenerate (k : ℂ) (hk : k≠0) (p v : E) (hp : fY p=0) (hv : dY p v=0) (hv0 : v≠0) :
    ∃ w, dY p w=0 ∧ (k*resY p v w).re≠0 := by
  obtain ⟨w,hw,h⟩ := Y_nondegenerate p v hp hv hv0
  let z := (k*resY p v w)⁻¹
  refine ⟨z • w,by simp [map_smul,hw],?_⟩
  have hn : k*resY p v (z • w)=1 := by
    unfold resY
    rw [vol_smul_last]
    change k*(z*resY p v w)=1
    rw [mul_left_comm]
    exact inv_mul_cancel₀ (mul_ne_zero hk h)
  rw [hn]
  norm_num

#print axioms W_real_nondegenerate
#print axioms Y_real_nondegenerate
end ThomasYauResidueTransition
