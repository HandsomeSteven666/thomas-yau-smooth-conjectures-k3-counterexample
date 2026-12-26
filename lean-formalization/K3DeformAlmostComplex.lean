import K3DeformVolume
noncomputable section
open scoped ComplexConjugate
open ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

def baseKernelVector (L : H→L[ℂ]ℂ) : H := (-L (0,1),L (1,0))

theorem baseKernelVector_zero (L : H→L[ℂ]ℂ) : L (baseKernelVector L)=0 := by
  rw [pair_linear_scalar_expand]
  unfold baseKernelVector
  dsimp
  ring
theorem baseKernel_wedge (L : H→L[ℂ]ℂ) (v : H) : wedge v (baseKernelVector L)=L v := by
  rw [pair_linear_scalar_expand L v]
  simp [wedge,baseKernelVector]
  ring

def shear (L : H→L[ℂ]ℂ) (a : ℂ) (v : H) : H :=
  v+(a*star (L v)) • baseKernelVector L

theorem shear_base (L : H→L[ℂ]ℂ) (a : ℂ) (v : H) : L (shear L a v)=L v := by
  simp [shear,baseKernelVector_zero]

theorem shear_cancel (L : H→L[ℂ]ℂ) (a : ℂ) (v : H) : shear L (-a) (shear L a v)=v := by
  unfold shear at *
  have he := shear_base L a v
  unfold shear at he
  rw [he]
  simp [Prod.ext_iff]

theorem shear_injective (L : H→L[ℂ]ℂ) (a : ℂ) : Function.Injective (shear L a) :=
  (show Function.LeftInverse (shear L (-a)) (shear L a) from shear_cancel L a).injective

theorem shear_neg (L : H→L[ℂ]ℂ) (a : ℂ) (v : H) : shear L a (-v)= -shear L a v := by
  simp [shear,smul_neg,add_comm,neg_smul]

theorem shear_wedge (L : H→L[ℂ]ℂ) (a : ℂ) (u v : H) :
    wedge (shear L a u) (shear L a v)=wedge u v-a*(star (L u)*L v-star (L v)*L u) := by
  have h1 := baseKernel_wedge L u
  have h2 := baseKernel_wedge L v
  unfold shear wedge at *
  simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] at *
  rw [←h1,←h2]
  ring

def shearCoefficient (c : ℂ) (r : ℝ) : ℂ := Complex.I*(r:ℂ)/(2*c)

theorem shear_representation (c : ℂ) (hc : c≠0) (r : ℝ) (L : H→L[ℂ]ℂ) (u v : H) :
    c*wedge (shear L (shearCoefficient c r) u) (shear L (shearCoefficient c r) v)=
      c*wedge u v+((r*area (L u) (L v):ℝ):ℂ) := by
  rw [shear_wedge]
  push_cast
  rw [area_as_complex]
  unfold shearCoefficient
  field_simp [hc]
  ring

def packetShearCoefficient (k : ℂ) (p : Packet) (z : H) : ℂ :=
    shearCoefficient (coefficient k p z) (Real.sqrt 3*density p.kind (packetBaseCoord p z))

def packetI (k : ℂ) (p : Packet) (z u : H) : H :=
  let L := packetBaseD p z
  let a := packetShearCoefficient k p z
  shear L (-a) (Complex.I • shear L a u)

theorem packet_deformed_shear (k : ℂ) (hk : k≠0) (p : Packet) (z u v : H) (hz : z∈p.B) :
    deformedOmega k p z u v=
      coefficient k p z*wedge (shear (packetBaseD p z) (packetShearCoefficient k p z) u)
        (shear (packetBaseD p z) (packetShearCoefficient k p z) v) := by
  unfold packetShearCoefficient
  rw [shear_representation _ (coefficient_ne_zero k hk p z hz)]
  unfold deformedOmega
  rw [packetOmega_coefficient,packetBeta_formula,←mul_assoc]

theorem packetI_square (k : ℂ) (p : Packet) (z u : H) :
    packetI k p z (packetI k p z u)= -u := by
  let L := packetBaseD p z
  let a := packetShearCoefficient k p z
  have hc (v : H) : shear L a (shear L (-a) v)=v := by
    simpa only [neg_neg] using shear_cancel L (-a) v
  change shear L (-a) (Complex.I • shear L a (shear L (-a) (Complex.I • shear L a u)))= -u
  rw [hc,smul_smul,show Complex.I*Complex.I= -1 by exact Complex.I_mul_I,neg_one_smul,←shear_neg,shear_cancel]

theorem packetI_type (k : ℂ) (hk : k≠0) (p : Packet) (z u v : H) (hz : z∈p.B) :
    deformedOmega k p z (packetI k p z u) v=Complex.I*deformedOmega k p z u v := by
  rw [packet_deformed_shear k hk p z _ _ hz,packet_deformed_shear k hk p z u v hz]
  let L := packetBaseD p z
  let a := packetShearCoefficient k p z
  have hc (v : H) : shear L a (shear L (-a) v)=v := by
    simpa only [neg_neg] using shear_cancel L (-a) v
  change coefficient k p z*wedge (shear L a (shear L (-a) (Complex.I • shear L a u))) (shear L a v)=_
  rw [hc]
  simp [wedge]
  ring

theorem packetI_unique (k : ℂ) (hk : k≠0) (p : Packet) (z u V : H) (hz : z∈p.B)
    (h : ∀ w, deformedOmega k p z V w=Complex.I*deformedOmega k p z u w) : V=packetI k p z u := by
  by_contra hh
  have hne : V-packetI k p z u≠0 := sub_ne_zero.mpr hh
  obtain ⟨w,hw⟩ := packet_deformed_real_nondegenerate k hk p z (V-packetI k p z u) hz hne
  have hsub :
      deformedOmega k p z (V-packetI k p z u) w=deformedOmega k p z V w-deformedOmega k p z (packetI k p z u) w := by
    unfold deformedOmega
    rw [packetOmega_coefficient,packetOmega_coefficient,packetOmega_coefficient,
      packetBeta_formula,packetBeta_formula,packetBeta_formula,map_sub]
    simp [wedge,area,Complex.sub_re,Complex.sub_im]
    ring
  rw [hsub,h w,packetI_type k hk p z u w hz,sub_self,Complex.zero_re] at hw
  exact hw rfl

#print axioms packetI_square
#print axioms packetI_type
#print axioms packetI_unique
end ThomasYauDeform
