import K3DeformNijenhuis
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition
namespace ThomasYauDeform

theorem row_base_lift (a b c t : ℂ) (h : b≠0 ∨ c≠0) :
    ∃ v : E, v.1=t ∧ row a b c v=0 := by
  rcases h with hb|hc
  · refine ⟨(t,-a*t/b,0),rfl,?_⟩
    unfold row; dsimp; field_simp [hb]; ring
  · refine ⟨(t,0,-a*t/c),rfl,?_⟩
    unfold row; dsimp; field_simp [hc]; ring

theorem W_base_regular (q : E) (hq : fW q=0) (hn : q.1^12≠1) :
    ∀ t : ℂ, ∃ v : E, v.1=t ∧ dW q v=0 := by
  have h : (-3*q.2.1^2:ℂ)≠0 ∨ (2*q.2.2:ℂ)≠0 := by
    by_contra hh
    push_neg at hh
    have hx : q.2.1=0 := by
      rcases mul_eq_zero.mp hh.1 with h|h
      · norm_num at h
      · exact pow_eq_zero h
    have hy : q.2.2=0 := (mul_eq_zero.mp hh.2).resolve_left (by norm_num)
    apply hn
    simp [fW,hx,hy] at hq
    exact (sub_eq_zero.mp hq).symm
  intro t
  obtain ⟨v,hv,hr⟩ := row_base_lift (-12*q.1^11) _ _ t h
  exact ⟨v,hv,by rwa [dW_row]⟩

theorem Y_base_regular (q : E) (hq : fY q=0) :
    ∀ t : ℂ, ∃ v : E, v.1=t ∧ dY q v=0 := by
  have h : (-3*q.2.1^2:ℂ)≠0 ∨ (1-3*(q.1^12-1)*q.2.2^2:ℂ)≠0 := by
    by_contra hh
    push_neg at hh
    have hx : q.2.1=0 := by
      rcases mul_eq_zero.mp hh.1 with h|h
      · norm_num at h
      · exact pow_eq_zero h
    have hy : q.2.2≠0 := by intro he; simp [he] at hh
    have he : (q.1^12-1)*q.2.2^2=1 := by
      have hz : q.2.2*((q.1^12-1)*q.2.2^2-1)=0 := by
        unfold fY at hq
        rw [hx] at hq
        linear_combination -hq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hy)
    have hbad : (1:ℂ)-3=0 := by
      rw [mul_assoc,he,mul_one] at hh
      exact hh.2
    norm_num at hbad
  intro t
  obtain ⟨v,hv,hr⟩ := row_base_lift (-12*q.1^11*q.2.2^3) _ _ t h
  exact ⟨v,hv,by rwa [dY_row]⟩

theorem density_critical_zero (i : Kind) (t : ℂ) (ht : t^12=1) :
    density i t=0 := by
  cases i
  · exact rho_critical_zero t ht
  · exact rho_critical_zero t ht
  · have hi : (t⁻¹)^12=1 := by rw [inv_pow,ht,inv_one]
    simp [density,rhoInv,rho_critical_zero _ hi]
  · have hi : (t⁻¹)^12=1 := by rw [inv_pow,ht,inv_one]
    simp [density,rhoInv,rho_critical_zero _ hi]

theorem actual_packet_base_submersion (p : Packet) (z : H) (hz : z∈p.B)
    (hn : density p.kind (packetBaseCoord p z)≠0) :
    Surjective (packetBaseD p z) := by
  have ht : (p.ι z).1^12≠1 := fun h=>hn (density_critical_zero p.kind _ h)
  have he := (p.backward z hz).2.1
  have hl : ∀ t : ℂ, ∃ v : E, v.1=t ∧ dEq p.kind (p.ι z) v=0 := by
    cases h : p.kind
    · exact W_base_regular _ (by simpa [h,equation] using he) ht
    · exact Y_base_regular _ (by simpa [h,equation] using he)
    · exact W_base_regular _ (by simpa [h,equation] using he) ht
    · exact Y_base_regular _ (by simpa [h,equation] using he)
  intro t
  obtain ⟨v,hv,hd⟩ := hl t
  obtain ⟨u,hu⟩ := packet_tangent_onto p z hz v hd
  refine ⟨u,?_⟩
  change T (fderiv ℂ p.ι z u)=t
  rw [hu]
  exact hv

#print axioms actual_packet_base_submersion
end ThomasYauDeform
