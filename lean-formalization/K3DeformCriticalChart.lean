import K3DeformBaseNormal
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology Metric ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition
namespace ThomasYauDeform

theorem base_regular_of_not_critical_value (p : Packet) (z : H) (hz : z∈p.B)
    (hn : (packetBaseCoord p z)^12≠1) :
    Surjective (packetBaseD p z) := by
  have he := (p.backward z hz).2.1
  have hl : ∀ t : ℂ, ∃ v : E, v.1=t ∧ dEq p.kind (p.ι z) v=0 := by
    cases h : p.kind
    · exact W_base_regular _ (by simpa [h,equation] using he) hn
    · exact Y_base_regular _ (by simpa [h,equation] using he)
    · exact W_base_regular _ (by simpa [h,equation] using he) hn
    · exact Y_base_regular _ (by simpa [h,equation] using he)
  intro t
  obtain ⟨v,hv,hd⟩ := hl t
  obtain ⟨u,hu⟩ := packet_tangent_onto p z hz v hd
  refine ⟨u,?_⟩
  change T (fderiv ℂ p.ι z u)=t
  rw [hu]
  exact hv

theorem density_zero_on_critical_annulus (i : Kind) (t : ℂ)
    (hlo : 1/2<‖t‖) (hhi : ‖t‖<2) : density i t=0 := by
  cases i
  · exact rho_zero_of_norm t (by linarith)
  · exact rho_zero_of_norm t (by linarith)
  · have ht : 0<‖t‖ := by linarith
    have hi : 1/4≤‖t⁻¹‖ := by
      rw [norm_inv,←one_div]
      apply (le_div_iff₀ ht).mpr
      linarith
    simp [density,rhoInv,rho_zero_of_norm _ hi]
  · have ht : 0<‖t‖ := by linarith
    have hi : 1/4≤‖t⁻¹‖ := by
      rw [norm_inv,←one_div]
      apply (le_div_iff₀ ht).mpr
      linarith
    simp [density,rhoInv,rho_zero_of_norm _ hi]

theorem norm_critical_value (t : ℂ) (ht : t^12=1) : ‖t‖=1 := by
  have he : ‖t‖^12=1 := by rw [←norm_pow,ht,norm_one]
  by_contra h
  rcases lt_or_gt_of_ne h with hl|hg
  · have h' := pow_lt_one₀ (norm_nonneg t) hl (by norm_num : (12:ℕ)≠0)
    linarith
  · have h' := one_lt_pow₀ hg (by norm_num : (12:ℕ)≠0)
    linarith

theorem actual_critical_neighbourhood_complex (k : ℂ) (p : Packet) (z : H) (hz : z∈p.B)
    (hn : ¬Surjective (packetBaseD p z)) :
    ∃ U : Set H, IsOpen U ∧ z∈U ∧ U⊆p.B ∧
      ∀ x∈U, (∀ v : H, packetI k p x v=Complex.I • v) ∧
        (∀ u v : H, deformedOmega k p x u v=packetOmega k p x u v) := by
  have ht : (packetBaseCoord p z)^12=1 := by
    by_contra h
    exact hn (base_regular_of_not_critical_value p z hz h)
  have hnorm := norm_critical_value _ ht
  let V : Set ℂ := {t | 1/2<‖t‖}∩{t | ‖t‖<2}
  have ho : IsOpen V := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hp : ContinuousOn (packetBaseCoord p) p.B := (T.continuous.comp_continuousOn p.smoothι.continuousOn)
  have hU : IsOpen (p.B ∩ packetBaseCoord p ⁻¹' V) :=
    hp.isOpen_inter_preimage p.openB ho
  refine ⟨p.B∩packetBaseCoord p ⁻¹' V,hU,⟨hz,by constructor <;> change (_:ℝ)<_ <;> rw [hnorm] <;> norm_num⟩,
    fun _ h=>h.1,?_⟩
  intro x hx
  have hd := density_zero_on_critical_annulus p.kind _ hx.2.1 hx.2.2
  have hcoeff : packetShearCoefficient k p x=0 := by
    simp [packetShearCoefficient,shearCoefficient,hd]
  refine ⟨fun v=>by simp [packetI,hcoeff,shear],fun u v=>?_⟩
  unfold deformedOmega
  rw [packetBeta_formula,hd]
  simp

#print axioms actual_critical_neighbourhood_complex
end ThomasYauDeform
