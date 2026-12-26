import K3DeformActualAlmostComplex
import K3DeformSmoothClosed
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition
namespace ThomasYauDeform

theorem packetBaseD_smooth_eval (p : Packet) (v : H) :
    ContDiffOn ℝ ∞ (fun z=>packetBaseD p z v) p.B := by
  have hd : ContDiffOn ℂ ∞ (fderiv ℂ p.ι) p.B := p.smoothι.fderiv_of_isOpen p.openB (by simp)
  have he : ContDiffOn ℂ ∞ (fun z=>T (fderiv ℂ p.ι z v)) p.B :=
    T.contDiff.comp_contDiffOn (hd.clm_apply contDiffOn_const)
  exact he.restrict_scalars (𝕜:=ℝ)

theorem packetBaseD_smooth_variable (p : Packet) (V : H→H) (hV : ContDiffOn ℝ ∞ V p.B) :
    ContDiffOn ℝ ∞ (fun z=>packetBaseD p z (V z)) p.B := by
  have h : (fun z=>packetBaseD p z (V z)) =
    (fun z=>(V z).1*packetBaseD p z (1,0)+(V z).2*packetBaseD p z (0,1)) :=
      funext (fun z=>pair_linear_scalar_expand _ _)
  rw [h]
  exact (hV.fst.mul (packetBaseD_smooth_eval p _)).add (hV.snd.mul (packetBaseD_smooth_eval p _))

theorem packetKernel_smooth (p : Packet) :
    ContDiffOn ℝ ∞ (fun z=>baseKernelVector (packetBaseD p z)) p.B :=
  (packetBaseD_smooth_eval p (0,1)).neg.prodMk (packetBaseD_smooth_eval p (1,0))

theorem packetShearCoefficient_smooth (k : ℂ) (hk : k≠0) (p : Packet) :
    ContDiffOn ℝ ∞ (packetShearCoefficient k p) p.B := by
  have hc : ContDiffOn ℝ ∞ (coefficient k p) p.B := (coefficient_holomorphic k p).restrict_scalars (𝕜:=ℝ)
  have hd := (density_smooth p.kind).comp_contDiffOn (packetBaseCoord_real_smooth p)
  have hd' : ContDiffOn ℝ ∞ (fun z=>((Real.sqrt 3*density p.kind (packetBaseCoord p z):ℝ):ℂ)) p.B :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiff_const.contDiffOn.mul hd)
  unfold packetShearCoefficient shearCoefficient
  have hn : ContDiffOn ℝ ∞ (fun z=>Complex.I*((Real.sqrt 3*density p.kind (packetBaseCoord p z):ℝ):ℂ)) p.B :=
    contDiff_const.contDiffOn.mul hd'
  have hden : ContDiffOn ℝ ∞ (fun z=>(2:ℂ)*coefficient k p z) p.B :=
    contDiff_const.contDiffOn.mul hc
  have hi : ContDiffOn ℝ ∞ (fun z=>((2:ℂ)*coefficient k p z)⁻¹) p.B := by
    intro z hz
    have hne : (2:ℂ)*coefficient k p z≠0 := mul_ne_zero (by norm_num) (coefficient_ne_zero k hk p z hz)
    exact ((contDiffAt_inv ℝ hne).comp z (hden.contDiffAt (p.openB.mem_nhds hz))).contDiffWithinAt
  simpa only [div_eq_mul_inv] using hn.mul hi

theorem shear_smooth_packet (p : Packet) (A : H→ℂ) (V : H→H)
    (hA : ContDiffOn ℝ ∞ A p.B) (hV : ContDiffOn ℝ ∞ V p.B) :
    ContDiffOn ℝ ∞ (fun z=>shear (packetBaseD p z) (A z) (V z)) p.B := by
  have hconj : ContDiffOn ℝ ∞ (fun z=>star (packetBaseD p z (V z))) p.B :=
    Complex.conjCLE.contDiff.comp_contDiffOn (packetBaseD_smooth_variable p V hV)
  have hscalar := hA.mul hconj
  have hker := packetKernel_smooth p
  have h1 : ContDiffOn ℝ ∞ (fun z=>(A z*star (packetBaseD p z (V z)))* (baseKernelVector (packetBaseD p z)).1) p.B :=
    hscalar.mul hker.fst
  have h2 : ContDiffOn ℝ ∞ (fun z=>(A z*star (packetBaseD p z (V z)))* (baseKernelVector (packetBaseD p z)).2) p.B :=
    hscalar.mul hker.snd
  exact hV.add (h1.prodMk h2)

theorem packetI_smooth (k : ℂ) (hk : k≠0) (p : Packet) (u : H) :
    ContDiffOn ℝ ∞ (fun z=>packetI k p z u) p.B := by
  have ha := packetShearCoefficient_smooth k hk p
  have hv := shear_smooth_packet p (packetShearCoefficient k p) (fun _=>u) ha contDiffOn_const
  have hv' : ContDiffOn ℝ ∞ (fun z=>Complex.I • shear (packetBaseD p z) (packetShearCoefficient k p z) u) p.B :=
    (contDiff_const.contDiffOn.mul hv.fst).prodMk (contDiff_const.contDiffOn.mul hv.snd)
  exact shear_smooth_packet p (fun z=> -packetShearCoefficient k p z) _ ha.neg hv'

#print axioms packetI_smooth
end ThomasYauDeform
