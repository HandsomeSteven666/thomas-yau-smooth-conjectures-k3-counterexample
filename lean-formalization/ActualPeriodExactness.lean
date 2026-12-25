import GlobalRealPrimitive
open scoped Topology
noncomputable section
open Set Filter MeasureTheory Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive

theorem globalPrimitive_continuous (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0) :
    Continuous (globalRealPrimitive c hc hu hl) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨C,hp⟩ := actual_primitive_chart_cover c hc p
  let z : C.target := C.chart ⟨p,hp⟩
  have hco : ContinuousAt (fun q : Curve c=>C.coord q.val) p :=
    (C.coord_diff ⟨p,hp⟩).continuousAt.comp continuous_subtype_val.continuousAt
  have hd := (globalPrimitive_chart_deriv c hc hu hl C z).continuousAt
  have hdc : ContinuousAt (globalInChart c hc hu hl C) (C.coord p.val) := by
    rw [C.coord_eq ⟨p,hp⟩]
    exact hd
  have hcomp : ContinuousAt (fun q : Curve c => globalInChart c hc hu hl C (C.coord q.val)) p :=
    hdc.tendsto.comp hco.tendsto
  apply hcomp.congr_of_eventuallyEq
  filter_upwards [C.source_open.mem_nhds hp] with q hq
  rw [globalInChart,dif_pos (chartCoord_mem C q hq)]
  have hcoord : (⟨C.coord q.val,chartCoord_mem C q hq⟩ : C.target)=C.chart ⟨q,hq⟩ :=
    Subtype.ext (C.coord_eq ⟨q,hq⟩)
  rw [hcoord,C.chart.symm_apply_apply]

def primitiveInChart {c : ℝ} (G : Curve c→ℝ) (C : PrimitiveChart c) (z : ℂ) : ℝ :=
  if hz : z∈C.target then G (C.chart.symm ⟨z,hz⟩).val else 0
def ActualRealExact (c : ℝ) (G : Curve c→ℝ) : Prop :=
  Continuous G ∧ ∀ (C : PrimitiveChart c) (z : C.target),
    HasFDerivAt (primitiveInChart G C) (Complex.reCLM.comp ((C.Y z*C.dx z) • (1 : ℂ→L[ℝ]ℂ))) z.val
theorem actual_real_period_exact :
    ∃ c ∈ Ioo (0:ℝ) 1, ∃ G : Curve c→ℝ, ActualRealExact c G := by
  obtain ⟨c,hc,hu,hl⟩ := both_path_period_roots
  refine ⟨c,hc,globalRealPrimitive c hc.1 hu hl,globalPrimitive_continuous c hc.1 hu hl,?_⟩
  intro C z
  exact globalPrimitive_chart_deriv c hc.1 hu hl C z
#print axioms globalPrimitive_continuous
#print axioms actual_real_period_exact
end ThomasYauPrimitive
end
