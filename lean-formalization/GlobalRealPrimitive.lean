import PrimitiveGlobalLoop
open scoped Topology
noncomputable section
open Set MeasureTheory Filter Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive

def retractGraph (c : ℝ) (hc : 0<c) : C(Curve c,SixEdgeGraph) :=
  (⟨(actualGraphHomeo c hc).symm,(actualGraphHomeo c hc).symm.continuous⟩ : C(Over c (Tree c),SixEdgeGraph)).comp
    (globalTreeRetract c hc.le)
def retractTrajectory (c : ℝ) (hc : 0<c) (p : Curve c) : C(unitInterval,Curve c) :=
  (wholeCurve_to_tree c hc.le).toHomotopy.toContinuousMap.comp
    ⟨fun t => (t,p),continuous_id.prodMk continuous_const⟩
def globalRealPrimitive (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (p : Curve c) : ℝ :=
  graphPrimitive c hu hl (retractGraph c hc p)-pathIntegral hc (retractTrajectory c hc p)
theorem globalRealPrimitive_path (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (γ : C(unitInterval,Curve c)) :
    pathIntegral hc γ=globalRealPrimitive c hc hu hl (γ 1)-globalRealPrimitive c hc hu hl (γ 0) := by
  let H : C(unitInterval×unitInterval,Curve c) :=
    (wholeCurve_to_tree c hc.le).toHomotopy.toContinuousMap.comp
      (⟨fun p => (p.1,γ p.2),continuous_fst.prodMk (γ.continuous.comp continuous_snd)⟩ : C(unitInterval×unitInterval,unitInterval×Curve c))
  let δ : C(unitInterval,SixEdgeGraph) := (retractGraph c hc).comp γ
  have h0 : squareRow H 0=γ := by
    apply ContinuousMap.ext
    intro t
    exact (wholeCurve_to_tree c hc.le).toHomotopy.map_zero_left (γ t)
  have h1 : squareRow H 1=(graphCurve c hc).comp δ := by
    apply ContinuousMap.ext
    intro t
    change (wholeCurve_to_tree c hc.le).toHomotopy (1,γ t)=_
    have hmap : (wholeCurve_to_tree c hc.le).toHomotopy (1,γ t)=globalTreeIncl c (globalTreeRetract c hc.le (γ t)) :=
      (wholeCurve_to_tree c hc.le).toHomotopy.map_one_left (γ t)
    rw [hmap]
    change globalTreeIncl c (globalTreeRetract c hc.le (γ t))=
      globalTreeIncl c (actualGraphHomeo c hc ((actualGraphHomeo c hc).symm (globalTreeRetract c hc.le (γ t))))
    rw [(actualGraphHomeo c hc).apply_symm_apply]
  have hside (t : unitInterval) : squareCol H t=retractTrajectory c hc (γ t) := by
    apply ContinuousMap.ext
    intro s
    rfl
  have he := actual_square_boundary hc H
  rw [h0,h1,hside 1,hside 0,graph_pathIntegral c hc hu hl δ] at he
  unfold globalRealPrimitive
  change graphPrimitive c hu hl (δ 1)-graphPrimitive c hu hl (δ 0)-pathIntegral hc γ=
      pathIntegral hc (retractTrajectory c hc (γ 1))-pathIntegral hc (retractTrajectory c hc (γ 0)) at he
  change pathIntegral hc γ=
    (graphPrimitive c hu hl (δ 1)-pathIntegral hc (retractTrajectory c hc (γ 1)))-
    (graphPrimitive c hu hl (δ 0)-pathIntegral hc (retractTrajectory c hc (γ 0)))
  linarith

theorem pathIntegral_one_chart {c : ℝ} (hc : 0<c) (C : PrimitiveChart c)
    (γ : C(unitInterval,Curve c)) (hC : ∀ t, γ t∈C.source) :
    pathIntegral hc γ=chartValue C (γ 1)-chartValue C (γ 0) := by
  have hP := Classical.choose_spec (exists_pathPotential hc γ)
  have he := hP.2 C 0 1 (by norm_num) (by rintro p ⟨t,_,rfl⟩; exact hC t)
  change pathIntegral hc γ-Classical.choose (exists_pathPotential hc γ) 0=_
    at he
  rw [hP.1,sub_zero] at he
  exact he

def straightLine (z w : ℂ) (t : unitInterval) : ℂ := z+(t:ℂ)*(w-z)
theorem straightLine_cont (z w : ℂ) : Continuous (straightLine z w) := by unfold straightLine; fun_prop
theorem straightLine_start (z w : ℂ) : straightLine z w 0=z := by simp [straightLine]
theorem straightLine_end (z w : ℂ) : straightLine z w 1=w := by simp [straightLine]
theorem straightLine_ball {z w : ℂ} {r : ℝ} (hw : w∈Metric.ball z r) (t : unitInterval) :
    straightLine z w t∈Metric.ball z r := by
  rw [Metric.mem_ball,dist_eq_norm] at hw ⊢
  unfold straightLine
  rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact ((mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg (w-z))).trans_eq (one_mul _)).trans_lt hw

def chartLine {c : ℝ} (C : PrimitiveChart c) (z w : ℂ)
    (hline : ∀ t, straightLine z w t∈C.target) : C(unitInterval,Curve c) :=
  ⟨fun t => (C.chart.symm ⟨straightLine z w t,hline t⟩).val,
    continuous_subtype_val.comp (C.chart.symm.continuous.comp ((straightLine_cont z w).subtype_mk _))⟩
theorem chartLine_start {c : ℝ} (C : PrimitiveChart c) (z w : ℂ)
    (hline : ∀ t, straightLine z w t∈C.target) (hz : z∈C.target) :
    chartLine C z w hline 0=(C.chart.symm ⟨z,hz⟩).val := by
  change (C.chart.symm ⟨straightLine z w 0,_⟩).val=(C.chart.symm ⟨z,hz⟩).val
  congr 2
  exact Subtype.ext (straightLine_start z w)
theorem chartLine_end {c : ℝ} (C : PrimitiveChart c) (z w : ℂ)
    (hline : ∀ t:unitInterval, straightLine z w t∈C.target) (hw : w∈C.target) :
    chartLine C z w hline 1=(C.chart.symm ⟨w,hw⟩).val := by
  change (C.chart.symm ⟨straightLine z w 1,_⟩).val=(C.chart.symm ⟨w,hw⟩).val
  congr 2
  exact Subtype.ext (straightLine_end z w)
theorem chartValue_inverse {c : ℝ} (C : PrimitiveChart c) (z : C.target) :
    chartValue C (C.chart.symm z).val=(C.F z).re := by
  unfold chartValue
  rw [C.coord_eq (C.chart.symm z),C.chart.apply_symm_apply]
theorem globalPrimitive_chart_local (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (C : PrimitiveChart c) (z : C.target) :
    ∃ r : ℝ, 0<r ∧ ∃ h : Metric.ball z.val r⊆C.target,
    ∀ (w : ℂ) (hw : w∈Metric.ball z.val r),
      globalRealPrimitive c hc hu hl (C.chart.symm ⟨w,h hw⟩).val-
        globalRealPrimitive c hc hu hl (C.chart.symm z).val=(C.F w).re-(C.F z).re := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp C.target_open z.val z.property
  refine ⟨r,hr,hsub,?_⟩
  intro w hw
  have hline : ∀ t, straightLine z.val w t∈C.target := fun t => hsub (straightLine_ball hw t)
  let γ := chartLine C z.val w hline
  have hs : ∀ t, γ t∈C.source := fun t => (C.chart.symm ⟨straightLine z.val w t,hline t⟩).property
  have he := (globalRealPrimitive_path c hc hu hl γ).symm.trans (pathIntegral_one_chart hc C γ hs)
  rw [chartLine_start C z.val w hline z.property,chartLine_end C z.val w hline (hsub hw)] at he
  rw [chartValue_inverse,chartValue_inverse] at he
  exact he

def globalInChart (c : ℝ) (hc : 0<c) (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (C : PrimitiveChart c) (z : ℂ) : ℝ :=
  if hz : z∈C.target then globalRealPrimitive c hc hu hl (C.chart.symm ⟨z,hz⟩).val else 0
theorem globalPrimitive_chart_deriv (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (C : PrimitiveChart c) (z : C.target) :
    HasFDerivAt (globalInChart c hc hu hl C)
      (Complex.reCLM.comp ((C.Y z*C.dx z) • (1 : ℂ→L[ℝ]ℂ))) z.val := by
  obtain ⟨r,hr,hsub,he⟩ := globalPrimitive_chart_local c hc hu hl C z
  let k := globalRealPrimitive c hc hu hl (C.chart.symm z).val-(C.F z).re
  have hEq : globalInChart c hc hu hl C =ᶠ[𝓝 z.val] fun w => (C.F w).re+k := by
    filter_upwards [Metric.ball_mem_nhds z.val hr] with w hw
    rw [globalInChart,dif_pos (hsub hw)]
    have hh := he w hw
    change _=(C.F w).re+(globalRealPrimitive c hc hu hl (C.chart.symm z).val-(C.F z).re)
    linarith
  have hd := (Complex.reCLM.hasFDerivAt.comp z.val (C.primitive z.val z.property).complexToReal_fderiv).add_const k
  exact hd.congr_of_eventuallyEq hEq
#print axioms globalRealPrimitive_path
#print axioms globalPrimitive_chart_local
#print axioms globalPrimitive_chart_deriv
end ThomasYauPrimitive
end
