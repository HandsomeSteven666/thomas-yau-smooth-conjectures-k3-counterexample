import K3DeformNondegenerate
import K3DeformDarbouxShrink
noncomputable section
open Set Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart ThomasYauCompact ThomasYauK3Projection ThomasYauModelLocal
namespace ThomasYauDeform

def baseFar (m : Model) : Prop := ∃ t : ℂ, projection m=(t:OnePoint ℂ) ∧ (1/2:ℝ)<‖t‖

theorem density_zero_projection (i : Kind) (m : Model) (hm : m∈domain i) (t : ℂ)
    (hproj : projection m=(t:OnePoint ℂ)) (ht : 1/4≤‖t‖) :
    density i (coord i ⟨m,hm⟩).val.1=0 := by
  cases i
  · have h := projection_W_chart ⟨m,hm⟩
    rw [hproj] at h
    have he := OnePoint.coe_injective h
    change rho (actualWZeroHomeo ⟨m,hm⟩).val.1=0
    rw [←he]
    exact rho_zero_of_norm t ht
  · have h := projection_Y_chart ⟨m,hm⟩
    rw [hproj] at h
    have he := OnePoint.coe_injective h
    change rho (actualYZeroHomeo ⟨m,hm⟩).val.1=0
    rw [←he]
    exact rho_zero_of_norm t ht
  · have h := projection_infinity_W_chart ⟨m,hm⟩
    rw [hproj] at h
    let s := (actualInfinityWZeroHomeo ⟨m,hm⟩).val.1
    change (t:OnePoint ℂ)=invBase s at h
    have hs : s≠0 := by intro hz; simp [invBase,hz] at h
    have he : t=s⁻¹ := by apply OnePoint.coe_injective; simpa [invBase,hs] using h
    change rhoInv s=0
    unfold rhoInv
    rw [←he,rho_zero_of_norm t ht,zero_mul]
  · have h := projection_infinity_Y_chart ⟨m,hm⟩
    rw [hproj] at h
    let s := (actualInfinityYZeroHomeo ⟨m,hm⟩).val.1
    change (t:OnePoint ℂ)=invBase s at h
    have hs : s≠0 := by intro hz; simp [invBase,hz] at h
    have he : t=s⁻¹ := by apply OnePoint.coe_injective; simpa [invBase,hs] using h
    change rhoInv s=0
    unfold rhoInv
    rw [←he,rho_zero_of_norm t ht,zero_mul]

theorem packetBeta_zero_far (p : Packet) (z u v : H) (hz : z∈p.B)
    (hfar : baseFar (p.chart.symm z)) : packetBeta p z u v=0 := by
  obtain ⟨t,ht,hn⟩ := hfar
  have h := density_zero_projection p.kind (p.chart.symm z) (p.A_domain (p.chart.map_target hz))
    t ht (by linarith [hn])
  rw [p.chart_inv_coord z hz] at h
  unfold packetBeta beta
  rw [h,zero_mul]

theorem DarbouxDomain_far (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hf : e.source⊆farBase) (m : Model) (hm : m∈DarbouxDomain e he) :
    baseFar m := by
  obtain ⟨z,rfl⟩ := hm
  exact ⟨cuspT (e.symm z.val),actualDarbouxEmbed_projection e he z,hf (e.map_target z.property)⟩

theorem packetBeta_zero_Darboux (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hf : e.source⊆farBase) (p : Packet) (z u v : H) (hz : z∈p.B)
    (hm : p.chart.symm z∈DarbouxDomain e he) : packetBeta p z u v=0 :=
  packetBeta_zero_far p z u v hz (DarbouxDomain_far e he hf _ hm)

#print axioms density_zero_projection
#print axioms packetBeta_zero_Darboux
end ThomasYauDeform
