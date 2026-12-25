import GraphLowerPeriod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open Set MeasureTheory ThomasYauClosedPaths ThomasYauLocal
def rayDensity (c : ℝ) (i : Fin 3) (t : ℝ) : ℝ :=
  if i=0 then -c*horizontalF c (-c*t)
  else if i=1 then (verticalRoot c t*Complex.I).re
  else (lowerRoot c t*(-Complex.I)).re
def rayPrimitive (c : ℝ) (i : Fin 3) (t : ℝ) : ℝ := ∫ x in (0:ℝ)..t, rayDensity c i x
def commonEnd (c : ℝ) : ℝ := ∫ x in (0:ℝ)..(-c), horizontalF c x
theorem rayDensity_cont (c : ℝ) (i : Fin 3) : Continuous (rayDensity c i) := by
  unfold rayDensity
  split_ifs <;> simp only [lower_integrand,horizontalF,verticalRoot,upperRoot,rootRe,rootIm] <;> fun_prop
theorem rayPrimitive_deriv (c : ℝ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (rayPrimitive c i) (rayDensity c i t) t :=
  ((rayDensity_cont c i).integral_hasStrictDerivAt 0 t).hasDerivAt
theorem rayPrimitive_cont (c : ℝ) (i : Fin 3) : Continuous (rayPrimitive c i) :=
  continuous_iff_continuousAt.mpr (fun t => (rayPrimitive_deriv c i t).continuousAt)
theorem rayPrimitive_start (c : ℝ) (i : Fin 3) : rayPrimitive c i 0=0 := by simp [rayPrimitive]
theorem rayPrimitive_horizontal_end (c : ℝ) : rayPrimitive c 0 1=commonEnd c := by
  simp only [rayPrimitive,rayDensity,if_true]
  rw [intervalIntegral.integral_const_mul]
  have h := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (horizontalF c) (-c)
  simpa only [mul_zero,mul_one,smul_eq_mul,commonEnd] using h
theorem rayPrimitive_common_end (c : ℝ)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (i : Fin 3) : rayPrimitive c i 1=commonEnd c := by
  by_cases hi : i=0
  · subst i; exact rayPrimitive_horizontal_end c
  · by_cases hj : i=1
    · subst i
      simp only [rayPrimitive,rayDensity,hi,if_false,if_true,commonEnd]
      rw [intervalIntegral.integral_symm (-c) 0]
      linarith
    · simp only [rayPrimitive,rayDensity,hi,hj,if_false,commonEnd]
      rw [intervalIntegral.integral_symm (-c) 0]
      linarith
def signedRayPrimitive (c : ℝ) (i : Fin 3) (s : Bool) (t : ℝ) : ℝ :=
  if s then 2*commonEnd c-rayPrimitive c i t else rayPrimitive c i t
def signedRayDensity (c : ℝ) (i : Fin 3) (s : Bool) (t : ℝ) : ℝ :=
  if s then -rayDensity c i t else rayDensity c i t
theorem signedRayPrimitive_deriv (c : ℝ) (i : Fin 3) (s : Bool) (t : ℝ) :
    HasDerivAt (signedRayPrimitive c i s) (signedRayDensity c i s t) t := by
  cases s
  · exact rayPrimitive_deriv c i t
  · simpa [signedRayPrimitive,signedRayDensity] using (hasDerivAt_const t (2*commonEnd c)).sub (rayPrimitive_deriv c i t)
theorem signedRayPrimitive_cont (c : ℝ) (i : Fin 3) (s : Bool) :
    Continuous (signedRayPrimitive c i s) :=
  continuous_iff_continuousAt.mpr (fun t => (signedRayPrimitive_deriv c i s t).continuousAt)
theorem signedRayPrimitive_start (c : ℝ) (i : Fin 3) (s : Bool) :
    signedRayPrimitive c i s 0=if s then 2*commonEnd c else 0 := by
  cases s <;> simp [signedRayPrimitive,rayPrimitive_start]
theorem signedRayPrimitive_end (c : ℝ)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (i : Fin 3) (s : Bool) : signedRayPrimitive c i s 1=commonEnd c := by
  cases s <;> simp [signedRayPrimitive,rayPrimitive_common_end c hu hl] <;> ring
def graphPrimitiveParam (c : ℝ) (p : SixIntervals) : ℝ :=
  signedRayPrimitive c p.1.1 p.1.2 p.2
theorem graphPrimitiveParam_cont (c : ℝ) : Continuous (graphPrimitiveParam c) := by
  apply continuous_prod_of_discrete_left.mpr
  intro p
  exact (signedRayPrimitive_cont c p.1 p.2).comp continuous_subtype_val
theorem graphPrimitiveParam_respects (c : ℝ)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    {p q : SixIntervals} (h : GraphRel p q) : graphPrimitiveParam c p=graphPrimitiveParam c q := by
  rcases p with ⟨⟨i,s⟩,t⟩
  rcases q with ⟨⟨j,r⟩,v⟩
  rcases h with ⟨rfl,h|h⟩
  · rcases h with ⟨ht,hs⟩
    change t=0 at ht
    change s=r at hs
    subst t
    subst r
    simp [graphPrimitiveParam,signedRayPrimitive_start]
  · rcases h with ⟨rfl,h|h⟩
    · cases h; rfl
    · have ht : t=1 := h
      subst t
      simp [graphPrimitiveParam,signedRayPrimitive_end c hu hl]
def graphPrimitive (c : ℝ)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    : SixEdgeGraph → ℝ :=
  Quotient.lift (graphPrimitiveParam c) (fun _ _ h => graphPrimitiveParam_respects c hu hl h)
theorem graphPrimitive_cont (c : ℝ) (hu hl) :
    Continuous (graphPrimitive c hu hl) :=
  continuous_quot_lift _ (graphPrimitiveParam_cont c)
def actualTreePrimitive (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0) : Over c (Tree c) → ℝ :=
  graphPrimitive c hu hl ∘ (actualGraphHomeo c hc).symm
theorem actualTreePrimitive_cont (c : ℝ) (hc : 0<c) (hu hl) :
    Continuous (actualTreePrimitive c hc hu hl) :=
  (graphPrimitive_cont c hu hl).comp (actualGraphHomeo c hc).symm.continuous
theorem actualTreePrimitive_edge (c : ℝ) (hc : 0<c) (hu hl) (i : Fin 3) (s : Bool) (t : unitInterval) :
    actualTreePrimitive c hc hu hl (actualGraphParam c hc ((i,s),t))=signedRayPrimitive c i s t := by
  have hp : actualGraphHomeo c hc (Quotient.mk graphSetoid ((i,s),t))=actualGraphParam c hc ((i,s),t) := rfl
  unfold actualTreePrimitive
  rw [← hp,Function.comp_apply,(actualGraphHomeo c hc).symm_apply_apply]
  rfl
theorem signedRayDensity_actual (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) (t : unitInterval) :
    signedRayDensity c i s t=((graphEdge c hc.le i s t).val.2*branchVertex c i).re := by
  have h : hx c (1-(t:ℝ))= -(c*(t:ℝ)) := by
    unfold hx; ring
  by_cases hi : i=0
  · subst i
    cases s <;> simp [signedRayDensity,rayDensity,graphEdge,edgePlus,branchVertex,horizontal,h,ThomasYauClosedPaths.flip,Complex.mul_re,Complex.mul_im] <;> ring
  · by_cases hj : i=1
    · subst i
      cases s <;> simp [signedRayDensity,rayDensity,graphEdge,edgePlus,branchVertex,hi,up,ThomasYauClosedPaths.flip]
    · cases s <;> simp [signedRayDensity,rayDensity,graphEdge,edgePlus,branchVertex,hi,hj,conjugate,up,lowerRoot,ThomasYauClosedPaths.flip]
#print axioms signedRayPrimitive_deriv
#print axioms actualTreePrimitive_cont
#print axioms actualTreePrimitive_edge
#print axioms signedRayDensity_actual
end ThomasYauProjection
end
