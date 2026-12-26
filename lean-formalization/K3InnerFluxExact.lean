import K3EllipticFamily
import EllipticOrientedChordTransition
open scoped Topology
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
open ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

-- On the actual affine handle, the infinitesimal normal one-form of the
-- family of scaled embeddings is exact. This bypasses the need for a
-- general singular Hurewicz theorem on the handle.
def scaleFluxPotential {c : ℝ} (s : ℝ) (G : Curve c→ℝ) (p : Curve c) : ℝ :=
  s^4*(2*(p.val.1*p.val.2).re-5*G p)

def scaleFluxInChart {c : ℝ} (s : ℝ) (G : Curve c→ℝ) (C : PrimitiveChart c) (z : ℂ) : ℝ :=
  s^4*(2*(C.X z*C.Y z).re-5*primitiveInChart G C z)

def scaleChartVelocity {c : ℝ} (s : ℝ) (C : PrimitiveChart c) (z : ℂ) : ℂ × ℂ :=
  (2*(s:ℂ)*C.X z,3*(s:ℂ)^2*C.Y z)

def scaleChartTangent {c : ℝ} (s : ℝ) (C : PrimitiveChart c) (z v : ℂ) : ℂ × ℂ :=
  ((s:ℂ)^2*C.dx z*v,(s:ℂ)^3*C.dy z*v)

theorem scaleFluxInChart_actual {c : ℝ} (s : ℝ) (G : Curve c→ℝ) (C : PrimitiveChart c) (z : C.target) :
    scaleFluxInChart s G C z=scaleFluxPotential s G (C.chart.symm z).val := by
  unfold scaleFluxInChart scaleFluxPotential primitiveInChart
  rw [dif_pos z.property]
  have h := C.coordinates z
  rw [congrArg Prod.fst h,congrArg Prod.snd h]

theorem scaleChartVelocity_actual {c : ℝ} (s : ℝ) (C : PrimitiveChart c) (z : C.target) :
    HasDerivAt (fun t : ℝ => (scale c t (C.chart.symm z).val).val) (scaleChartVelocity s C z) s := by
  have hx := congrArg Prod.fst (C.coordinates z)
  have hy := congrArg Prod.snd (C.coordinates z)
  simp only [Prod.fst,Prod.snd] at hx hy
  have hX := (((hasDerivAt_id (s:ℂ)).pow 2).mul_const (C.X z)).comp_ofReal
  have hY := (((hasDerivAt_id (s:ℂ)).pow 3).mul_const (C.Y z)).comp_ofReal
  convert hX.prodMk hY using 1
  · funext t
    simp [scale,hx,hy,id]
  · simp [scaleChartVelocity,id]

theorem scaleChartTangent_actual {c : ℝ} (s : ℝ) (C : PrimitiveChart c) (z : C.target) :
    HasDerivAt (fun w : ℂ => ((s:ℂ)^2*C.X w,(s:ℂ)^3*C.Y w))
      ((s:ℂ)^2*C.dx z,(s:ℂ)^3*C.dy z) z.val :=
  ((C.dX z z.property).const_mul _).prodMk ((C.dY z z.property).const_mul _)

theorem scaleFlux_potential_deriv {c : ℝ} (s : ℝ) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (z : C.target) :
    HasFDerivAt (scaleFluxInChart s G C)
      (Complex.reCLM.comp (((s:ℂ)^4*(2*C.X z*C.dy z-3*C.Y z*C.dx z)) • (1:ℂ→L[ℝ]ℂ))) z.val := by
  have hprod := (C.dX z z.property).mul (C.dY z z.property)
  have hreal := Complex.reCLM.hasFDerivAt.comp z.val hprod.complexToReal_fderiv
  have h := ((hreal.const_mul 2).sub ((hG.2 C z).const_mul 5)).const_mul (s^4)
  convert h using 1
  ext v
  change (((s:ℂ)^4*(2*C.X z*C.dy z-3*C.Y z*C.dx z))*v).re =
    s^4*(2*((C.dx z*C.Y z+C.X z*C.dy z)*v).re-5*((C.Y z*C.dx z)*v).re)
  rw [←Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.sub_re,Complex.sub_im]
  norm_num
  ring

theorem scaleFlux_matches_symplectic {c : ℝ} (s : ℝ) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (z : C.target) (v : ℂ) :
    fderiv ℝ (scaleFluxInChart s G C) z.val v =
      (wedge (scaleChartVelocity s C z) (scaleChartTangent s C z v)).re := by
  rw [(scaleFlux_potential_deriv s hG C z).fderiv]
  have h : (s:ℂ)^4*(2*C.X z*C.dy z-3*C.Y z*C.dx z)*v =
    wedge (scaleChartVelocity s C z) (scaleChartTangent s C z v) := by
    simp [wedge,scaleChartVelocity,scaleChartTangent]
    ring
  exact congrArg Complex.re h

theorem scaleFlux_transport_original_form {c : ℝ} (s : ℝ) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (z : C.target) (v : ℂ)
    (q : ℂ→ℂ) (p U V : ℂ × ℂ) (k : ℂ)
    (hU : weightedMapD q p U=scaleChartVelocity s C z)
    (hV : weightedMapD q p V=scaleChartTangent s C z v)
    (hD : ∀ u v, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v) :
    fderiv ℝ (scaleFluxInChart s G C) z.val v=(residueCoeff k p*wedge U V).re := by
  rw [scaleFlux_matches_symplectic s hG C z v,←hU,←hV,hD]

#print axioms scaleChartVelocity_actual
#print axioms scaleFlux_matches_symplectic
#print axioms scaleFlux_transport_original_form
end ThomasYauPrimitive
