import K3GlobalFluxPotential
open scoped Topology ContDiff
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths
noncomputable section
namespace ThomasYauPrimitive

theorem primitiveChart_X_smooth {c : ℝ} (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ C.X C.target := by
  have h : DifferentiableOn ℂ C.X C.target :=
    fun z hz => (C.dX z hz).differentiableAt.differentiableWithinAt
  exact (h.contDiffOn C.target_open).restrict_scalars ℝ

theorem primitiveChart_Y_smooth {c : ℝ} (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ C.Y C.target := by
  have h : DifferentiableOn ℂ C.Y C.target :=
    fun z hz => (C.dY z hz).differentiableAt.differentiableWithinAt
  exact (h.contDiffOn C.target_open).restrict_scalars ℝ

theorem primitiveChart_dx_smooth {c : ℝ} (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ C.dx C.target := by
  have h : DifferentiableOn ℂ C.X C.target :=
    fun z hz => (C.dX z hz).differentiableAt.differentiableWithinAt
  have hd := (contDiffOn_infty_iff_deriv_of_isOpen C.target_open).mp (h.contDiffOn C.target_open)
  exact (hd.2.restrict_scalars ℝ).congr (fun z hz=>(C.dX z hz).deriv.symm)

theorem actual_primitive_chart_smooth {c : ℝ} {G : Curve c→ℝ} (hG : ActualRealExact c G) (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ (primitiveInChart G C) C.target := by
  rw [contDiffOn_infty_iff_fderiv_of_isOpen C.target_open]
  refine ⟨fun z hz => (hG.2 C ⟨z,hz⟩).differentiableAt.differentiableWithinAt,?_⟩
  have hA := (primitiveChart_Y_smooth C).mul (primitiveChart_dx_smooth C)
  have h : ContDiffOn ℝ ∞ (fun z => (C.Y z*C.dx z).re • Complex.reCLM-
      (C.Y z*C.dx z).im • Complex.imCLM) C.target :=
    ((Complex.reCLM.contDiff.comp_contDiffOn hA).smul contDiffOn_const).sub
      ((Complex.imCLM.contDiff.comp_contDiffOn hA).smul contDiffOn_const)
  apply h.congr
  intro z hz
  rw [(hG.2 C ⟨z,hz⟩).fderiv,←realForm_explicit]

def innerJointDomain {c : ℝ} (C : PrimitiveChart c) : Set (ℝ × ℂ) := Set.univ ×ˢ C.target

def innerJointGraph {c : ℝ} (C : PrimitiveChart c) (p : ℝ × ℂ) : ℂ × ℂ :=
  ((p.1:ℂ)^2*C.X p.2,(p.1:ℂ)^3*C.Y p.2)

theorem innerJointGraph_smooth {c : ℝ} (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ (innerJointGraph C) (innerJointDomain C) := by
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ => (p.1:ℂ)) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => C.X p.2) (innerJointDomain C) :=
    (primitiveChart_X_smooth C).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => C.Y p.2) (innerJointDomain C) :=
    (primitiveChart_Y_smooth C).comp contDiff_snd.contDiffOn (fun _ hp => hp.2)
  exact ((hs.pow 2).contDiffOn.mul hx).prodMk ((hs.pow 3).contDiffOn.mul hy)

theorem innerJointFlux_smooth {c : ℝ} {G : Curve c→ℝ} (hG : ActualRealExact c G) (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℂ => scaleFluxInChart p.1 G C p.2) (innerJointDomain C) := by
  have h : ContDiffOn ℝ ∞ (fun z=>2*(C.X z*C.Y z).re-5*primitiveInChart G C z) C.target :=
    ((contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn
      ((primitiveChart_X_smooth C).mul (primitiveChart_Y_smooth C)))).sub
      (contDiffOn_const.mul (actual_primitive_chart_smooth hG C)))
  exact (contDiff_fst.pow 4).contDiffOn.mul (h.comp contDiff_snd.contDiffOn (fun _ hp=>hp.2))

#print axioms actual_primitive_chart_smooth
#print axioms innerJointGraph_smooth
#print axioms innerJointFlux_smooth
end ThomasYauPrimitive
