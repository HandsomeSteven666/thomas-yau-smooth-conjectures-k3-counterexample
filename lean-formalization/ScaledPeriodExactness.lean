import ActualPeriodExactness
open scoped Topology
noncomputable section
open Set MeasureTheory Filter Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive

def unscaleActual (c s : ℝ) (hs : s≠0) (p : Scaled c s) : Curve c := by
  have hn : (s:ℂ)≠0 := by exact_mod_cast hs
  refine ⟨(p.val.1/(s:ℂ)^2,p.val.2/(s:ℂ)^3),?_⟩
  change (p.val.2/(s:ℂ)^3)^2=Q c (p.val.1/(s:ℂ)^2)
  unfold Q
  rw [div_pow,show p.val.2^2=(p.val.1+(c:ℂ)*(s:ℂ)^2)*(p.val.1^2+(s:ℂ)^4) from p.property]
  field_simp [hn]
  <;> ring
theorem continuous_unscaleActual (c s : ℝ) (hs : s≠0) : Continuous (unscaleActual c s hs) := by
  apply Continuous.subtype_mk
  exact ((continuous_fst.comp (continuous_subtype_val : Continuous (Subtype.val : Scaled c s→ℂ × ℂ))).div_const _).prodMk ((continuous_snd.comp continuous_subtype_val).div_const _)
def scaleActualHomeo (c s : ℝ) (hs : s≠0) : Curve c ≃ₜ Scaled c s where
  toFun := scale c s
  invFun := unscaleActual c s hs
  left_inv := by
    intro p
    have hn : (s:ℂ)≠0 := by exact_mod_cast hs
    apply Subtype.ext
    apply Prod.ext
    · change (s:ℂ)^2*p.val.1/(s:ℂ)^2=p.val.1
      field_simp [hn]
    · change (s:ℂ)^3*p.val.2/(s:ℂ)^3=p.val.2
      field_simp [hn]
  right_inv := by
    intro p
    have hn : (s:ℂ)≠0 := by exact_mod_cast hs
    apply Subtype.ext
    apply Prod.ext
    · change (s:ℂ)^2*(p.val.1/(s:ℂ)^2)=p.val.1
      field_simp [hn]
    · change (s:ℂ)^3*(p.val.2/(s:ℂ)^3)=p.val.2
      field_simp [hn]
  continuous_toFun := continuous_scale c s
  continuous_invFun := continuous_unscaleActual c s hs

def scaledPrimitive (c s : ℝ) (hs : s≠0) (G : Curve c→ℝ) (p : Scaled c s) : ℝ :=
  s^5*G (unscaleActual c s hs p)
theorem scaledPrimitive_continuous (c s : ℝ) (hs : s≠0) {G : Curve c→ℝ} (hG : Continuous G) :
    Continuous (scaledPrimitive c s hs G) :=
  continuous_const.mul (hG.comp (continuous_unscaleActual c s hs))
theorem scaledPrimitive_pullback (c s : ℝ) (hs : s≠0) (G : Curve c→ℝ) (p : Curve c) :
    scaledPrimitive c s hs G (scale c s p)=s^5*G p := by
  unfold scaledPrimitive
  rw [show unscaleActual c s hs (scale c s p)=p from (scaleActualHomeo c s hs).left_inv p]

def scaledPrimitiveInChart {c : ℝ} (s : ℝ) (hs : s≠0) (G : Curve c→ℝ) (C : PrimitiveChart c) (z : ℂ) : ℝ :=
  if hz : z∈C.target then scaledPrimitive c s hs G (scale c s (C.chart.symm ⟨z,hz⟩).val) else 0
theorem scaledPrimitiveInChart_eq {c : ℝ} (s : ℝ) (hs : s≠0) (G : Curve c→ℝ) (C : PrimitiveChart c) :
    scaledPrimitiveInChart s hs G C = fun z=>s^5*primitiveInChart G C z := by
  funext z
  by_cases hz : z∈C.target
  · simp [scaledPrimitiveInChart,primitiveInChart,hz,scaledPrimitive_pullback]
  · simp [scaledPrimitiveInChart,primitiveInChart,hz]
theorem scaledPrimitive_chart_deriv {c : ℝ} (s : ℝ) (hs : s≠0) {G : Curve c→ℝ} (hG : ActualRealExact c G)
    (C : PrimitiveChart c) (z : C.target) :
    HasFDerivAt (scaledPrimitiveInChart s hs G C)
      (Complex.reCLM.comp ((((s:ℂ)^3*C.Y z)*((s:ℂ)^2*C.dx z)) • (1 : ℂ→L[ℝ]ℂ))) z.val := by
  rw [scaledPrimitiveInChart_eq]
  have h := (hG.2 C z).const_mul (s^5)
  convert h using 1
  ext x
  change ((((s:ℂ)^3*C.Y z)*((s:ℂ)^2*C.dx z))*x).re=s^5*((C.Y z*C.dx z)*x).re
  rw [show ((s:ℂ)^3*C.Y z)*((s:ℂ)^2*C.dx z)*x = (s:ℂ)^5*(C.Y z*C.dx z*x) by ring]
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
theorem actual_scaled_period_exact :
    ∃ c∈Ioo (0:ℝ) 1, ∃ G : Curve c→ℝ, ActualRealExact c G ∧
      ∀ s : ℝ, ∀ hs : s≠0, Continuous (scaledPrimitive c s hs G) ∧
       (∀ (C : PrimitiveChart c) (z : C.target),
       HasFDerivAt (scaledPrimitiveInChart s hs G C)
        (Complex.reCLM.comp ((((s:ℂ)^3*C.Y z)*((s:ℂ)^2*C.dx z)) • (1 : ℂ→L[ℝ]ℂ))) z.val) := by
  obtain ⟨c,hc,G,hG⟩ := actual_real_period_exact
  exact ⟨c,hc,G,hG,fun s hs=>⟨scaledPrimitive_continuous c s hs hG.1,scaledPrimitive_chart_deriv s hs hG⟩⟩
#print axioms scaleActualHomeo
#print axioms scaledPrimitive_chart_deriv
#print axioms actual_scaled_period_exact
end ThomasYauPrimitive
end
