import ScaledPeriodExactness
open scoped Topology
noncomputable section
open Set Filter Classical
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive
theorem actual_exact_pullback {c : ℝ} (hc : 0<c) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (f : ℂ→Curve c) (w dx : ℂ) (hf : ContinuousAt f w)
    (hx : HasDerivAt (fun v => (f v).val.1) dx w)
    (hy : DifferentiableAt ℂ (fun v => (f v).val.2) w) :
    HasFDerivAt (fun v => G (f v))
      (Complex.reCLM.comp (((f w).val.2*dx) • (1 : ℂ→L[ℝ]ℂ))) w := by
  obtain ⟨C,hC⟩ := actual_primitive_chart_cover c hc (f w)
  let T : ℂ→ℂ := fun v => C.coord (f v).val
  have hT : DifferentiableAt ℂ T w := by
    have hd := C.coord_diff ⟨f w,hC⟩
    exact hd.comp w (hx.differentiableAt.prodMk hy)
  have hmem : T w∈C.target := chartCoord_mem C (f w) hC
  have hsource : ∀ᶠ v in 𝓝 w, f v∈C.source :=
    hf.tendsto (C.source_open.mem_nhds hC)
  have hX : (fun v => C.X (T v)) =ᶠ[𝓝 w] fun v => (f v).val.1 := by
    filter_upwards [hsource] with v hv
    exact congrArg Prod.fst (chartCoord_inv C (f v) hv)
  have hY : C.Y (T w)=(f w).val.2 := congrArg Prod.snd (chartCoord_inv C (f w) hC)
  have hdx : C.dx (T w)*deriv T w=dx :=
    (((C.dX _ hmem).comp w hT.hasDerivAt).congr_of_eventuallyEq hX.symm).deriv.symm.trans hx.deriv
  have hder := (hG.2 C ⟨T w,hmem⟩).comp w hT.hasDerivAt.complexToReal_fderiv
  have heq : (fun v => G (f v)) =ᶠ[𝓝 w] (primitiveInChart G C ∘ T) := by
    filter_upwards [hsource] with v hv
    have ht := chartCoord_mem C (f v) hv
    change G (f v)=primitiveInChart G C (C.coord (f v).val)
    rw [primitiveInChart,dif_pos ht]
    have he : (⟨C.coord (f v).val,ht⟩ : C.target)=C.chart ⟨f v,hv⟩ :=
      Subtype.ext (C.coord_eq ⟨f v,hv⟩)
    rw [he,C.chart.symm_apply_apply]
  have hd := hder.congr_of_eventuallyEq heq
  convert hd using 1
  ext v
  change (((f w).val.2*dx)*v).re=(C.Y (T w)*C.dx (T w)*(deriv T w*v)).re
  rw [show (C.Y (T w)*C.dx (T w)*(deriv T w*v)) = C.Y (T w)*(C.dx (T w)*deriv T w)*v by ring,hdx,hY]
#print axioms actual_exact_pullback
end ThomasYauPrimitive
end
