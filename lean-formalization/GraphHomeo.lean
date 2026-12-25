import Mathlib.Topology.Instances.AddCircle
import Mathlib.Topology.Homotopy.Path
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Path
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic
open scoped Topology

open Set MeasureTheory
namespace ThomasYauPeriod
noncomputable section

def posIntegrand (c t : ℝ) : ℝ :=
  c * Real.sqrt (c * (1 - t) * (1 + c^2 * t^2))

def negIntegrand (c t : ℝ) : ℝ :=
  Real.sqrt ((Real.sqrt (c^2 + t^2) - c)/2) * Real.sqrt (1 - t^2)

def B (c : ℝ) : ℝ :=
  (∫ t in (0:ℝ)..1, posIntegrand c t) -
  (∫ t in (0:ℝ)..1, negIntegrand c t)

theorem pos_joint_cont : Continuous (Function.uncurry posIntegrand) := by
  unfold Function.uncurry posIntegrand
  fun_prop

theorem neg_joint_cont : Continuous (Function.uncurry negIntegrand) := by
  unfold Function.uncurry negIntegrand
  fun_prop

theorem B_cont : Continuous B := by
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    pos_joint_cont 0 1).sub
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    neg_joint_cont 0 1)

theorem pos_cont (c : ℝ) : Continuous (posIntegrand c) := by
  unfold posIntegrand
  fun_prop

theorem neg_cont (c : ℝ) : Continuous (negIntegrand c) := by
  unfold negIntegrand
  fun_prop

theorem B_zero : B 0 < 0 := by
  have hn : 0 < ∫ t in (0:ℝ)..1, negIntegrand 0 t := by
    apply intervalIntegral.integral_pos (by norm_num) (neg_cont 0).continuousOn
    · intro x hx
      unfold negIntegrand
      positivity
    · refine ⟨1/2, by norm_num, ?_⟩
      unfold negIntegrand
      norm_num
  simpa [B, posIntegrand] using hn

theorem pos_one_lower (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : 1-t ≤ posIntegrand 1 t := by
  have h1t : 0 ≤ 1-t := by linarith [ht.2]
  have hs : (1-t)^2 ≤ 1 * (1-t) * (1+1^2*t^2) := by
    nlinarith [mul_nonneg h1t ht.1, mul_nonneg h1t (sq_nonneg t)]
  have h := Real.sqrt_le_sqrt hs
  rw [Real.sqrt_sq h1t] at h
  simpa [posIntegrand] using h

theorem neg_one_upper (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : negIntegrand 1 t ≤ t/2 := by
  have ht2 : 0 ≤ t^2 := sq_nonneg t
  have hq : 1^2 + t^2 ≤ (1+t^2/2)^2 := by nlinarith [sq_nonneg (t^2)]
  have hs := Real.sqrt_le_sqrt hq
  rw [Real.sqrt_sq (by positivity : 0 ≤ 1+t^2/2)] at hs
  have ha : (Real.sqrt (1^2+t^2)-1)/2 ≤ (t/2)^2 := by nlinarith
  have hb := Real.sqrt_le_sqrt ha
  rw [Real.sqrt_sq (by linarith [ht.1] : 0 ≤ t/2)] at hb
  have hc : Real.sqrt (1-t^2) ≤ 1 := by
    simpa using (Real.sqrt_le_sqrt (show 1-t^2 ≤ 1 by nlinarith))
  calc
    negIntegrand 1 t ≤ Real.sqrt ((Real.sqrt (1^2+t^2)-1)/2) * 1 := by
      unfold negIntegrand
      exact mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg _)
    _ ≤ t/2 := by simpa using hb

theorem B_one : 0 < B 1 := by
  have hle : (0:ℝ) ≤ 1 := by norm_num
  have hcsub : Continuous (fun t : ℝ => 1-t) := by fun_prop
  have hcdiv : Continuous (fun t : ℝ => t/2) := by fun_prop
  have hp : (∫ t in (0:ℝ)..1, (1-t)) ≤ ∫ t in (0:ℝ)..1, posIntegrand 1 t :=
    intervalIntegral.integral_mono_on hle (hcsub.intervalIntegrable 0 1) ((pos_cont 1).intervalIntegrable 0 1) pos_one_lower
  have hn : (∫ t in (0:ℝ)..1, negIntegrand 1 t) ≤ ∫ t in (0:ℝ)..1, t/2 :=
    intervalIntegral.integral_mono_on hle ((neg_cont 1).intervalIntegrable 0 1) (hcdiv.intervalIntegrable 0 1) neg_one_upper
  have hpa : (∫ t in (0:ℝ)..1, (1-t)) = 1/2 := by
    have hconst : IntervalIntegrable (fun _ : ℝ => (1:ℝ)) volume 0 1 := continuous_const.intervalIntegrable 0 1
    have hid : IntervalIntegrable (fun t : ℝ => t) volume 0 1 := continuous_id.intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub hconst hid, intervalIntegral.integral_const, integral_id]
    norm_num
  have hna : (∫ t in (0:ℝ)..1, t/2) = 1/4 := by
    simp_rw [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const, integral_id]
    norm_num
  rw [hpa] at hp
  rw [hna] at hn
  unfold B
  linarith

theorem actual_period_root : ∃ c ∈ Ioo (0:ℝ) 1, B c = 0 := by
  have hm : (0:ℝ) ∈ Icc (B 0) (B 1) := ⟨B_zero.le, B_one.le⟩
  obtain ⟨c,hc,hcz⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) B_cont.continuousOn hm
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hcz⟩
  · intro h
    subst c
    linarith [B_zero]
  · intro h
    subst c
    linarith [B_one]

end
end ThomasYauPeriod
#print axioms ThomasYauPeriod.actual_period_root


noncomputable section
open Set MeasureTheory
namespace ThomasYauLocal

def rootRe (c t : ℝ) := Real.sqrt ((Real.sqrt (c^2+t^2)+c)/2)
def rootIm (c t : ℝ) := Real.sqrt ((Real.sqrt (c^2+t^2)-c)/2)
def upperRoot (c t : ℝ) : ℂ := (rootRe c t : ℂ) + (rootIm c t : ℂ)*Complex.I

theorem sqrt_parts (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    rootRe c t ^ 2 - rootIm c t ^ 2 = c ∧ 2*rootRe c t*rootIm c t = t := by
  have hnorm : c ≤ Real.sqrt (c^2+t^2) := by
    have h := Real.sqrt_le_sqrt (show c^2 ≤ c^2+t^2 by nlinarith)
    rwa [Real.sqrt_sq hc] at h
  have hu : rootRe c t ^ 2 = (Real.sqrt (c^2+t^2)+c)/2 := by
    unfold rootRe
    exact Real.sq_sqrt (by positivity)
  have hv : rootIm c t ^ 2 = (Real.sqrt (c^2+t^2)-c)/2 := by
    unfold rootIm
    exact Real.sq_sqrt (by linarith)
  constructor
  · linarith
  · have hsq : (2*rootRe c t*rootIm c t)^2 = t^2 := by
      calc
        _ = 4*(rootRe c t)^2*(rootIm c t)^2 := by ring
        _ = t^2 := by
          rw [hu,hv]
          have hs := Real.sq_sqrt (show 0 ≤ c^2+t^2 by positivity)
          nlinarith
    apply (mul_self_inj_of_nonneg (show 0 ≤ 2*rootRe c t*rootIm c t by unfold rootRe rootIm; positivity) ht).1
    simpa only [pow_two] using hsq

theorem upperRoot_sq (c t : ℝ) (hc : 0 ≤ c) (ht : 0 ≤ t) :
    upperRoot c t ^ 2 = (c : ℂ)+(t : ℂ)*Complex.I := by
  obtain ⟨h1,h2⟩ := sqrt_parts c t hc ht
  apply Complex.ext <;> simp [upperRoot, pow_two, Complex.mul_re, Complex.mul_im] <;> nlinarith

def verticalRoot (c t : ℝ) : ℂ := upperRoot c t * (Real.sqrt (1-t^2) : ℂ)

theorem verticalRoot_sq (c t : ℝ) (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1) :
    verticalRoot c t ^ 2 = ((t:ℂ)*Complex.I+c)*(((t:ℂ)*Complex.I)^2+1) := by
  unfold verticalRoot
  rw [mul_pow, upperRoot_sq c t hc ht.1]
  have ht2 : 0 ≤ 1-t^2 := by nlinarith [mul_nonneg ht.1 (show 0 ≤ 1-t by linarith [ht.2])]
  have h := Real.sq_sqrt ht2
  have hC : (↑(Real.sqrt (1-t^2)) : ℂ)^2 = (1:ℂ)-(t:ℂ)^2 := by exact_mod_cast h
  rw [hC]
  have hI : ((t:ℂ)*Complex.I)^2 = -(t:ℂ)^2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI]
  ring

theorem vertical_integrand (c t : ℝ) :
    (verticalRoot c t * Complex.I).re = -ThomasYauPeriod.negIntegrand c t := by
  simp [verticalRoot,upperRoot,rootIm,ThomasYauPeriod.negIntegrand,Complex.mul_re,Complex.mul_im]

def horizontalF (c x : ℝ) := Real.sqrt ((x+c)*(1+x^2))

theorem horizontal_change (c : ℝ) :
    (∫ x in -c..0, horizontalF c x) = (∫ t in (0:ℝ)..1, ThomasYauPeriod.posIntegrand c t) := by
  have hh := intervalIntegral.smul_integral_comp_mul_left (a:=0) (b:=1) (horizontalF c) (-c)
  simp only [mul_zero,mul_one,smul_eq_mul] at hh
  rw [intervalIntegral.integral_symm (-c) 0] at hh
  have hEq : (∫ x in -c..0, horizontalF c x) = c * ∫ t in (0:ℝ)..1, horizontalF c (-c*t) := by
    simpa only [neg_mul, neg_neg] using (congrArg Neg.neg hh).symm
  rw [hEq, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t ht
  unfold horizontalF ThomasYauPeriod.posIntegrand
  apply congrArg (fun z : ℝ => c * Real.sqrt z)
  ring

theorem actual_path_real_period_root : ∃ c ∈ Ioo (0:ℝ) 1,
    (∫ x in -c..0, horizontalF c x) +
    (∫ t in (0:ℝ)..1, (verticalRoot c t * Complex.I).re) = 0 := by
  obtain ⟨c,hc,hB⟩ := ThomasYauPeriod.actual_period_root
  refine ⟨c,hc,?_⟩
  rw [horizontal_change]
  simp_rw [vertical_integrand]
  rw [intervalIntegral.integral_neg]
  simpa [ThomasYauPeriod.B,sub_eq_add_neg] using hB

end ThomasYauLocal
end
#print axioms ThomasYauLocal.sqrt_parts
#print axioms ThomasYauLocal.verticalRoot_sq
#print axioms ThomasYauLocal.actual_path_real_period_root


noncomputable section
open Set MeasureTheory
namespace ThomasYauLocal

def lowerRoot (c t : ℝ) : ℂ := starRingEnd ℂ (verticalRoot c t)

theorem lower_integrand (c t : ℝ) :
    (lowerRoot c t * (-Complex.I)).re = (verticalRoot c t * Complex.I).re := by
  simp [lowerRoot,Complex.mul_re,Complex.mul_im]

theorem both_path_period_roots : ∃ c ∈ Ioo (0:ℝ) 1,
    ((∫ x in -c..0, horizontalF c x) +
     (∫ t in (0:ℝ)..1, (verticalRoot c t*Complex.I).re) = 0) ∧
    ((∫ x in -c..0, horizontalF c x) +
     (∫ t in (0:ℝ)..1, (lowerRoot c t*(-Complex.I)).re) = 0) := by
  obtain ⟨c,hc,hz⟩ := actual_path_real_period_root
  exact ⟨c,hc,hz,by simpa only [lower_integrand] using hz⟩

end ThomasYauLocal
end
#print axioms ThomasYauLocal.both_path_period_roots


noncomputable section
open Set MeasureTheory
namespace ThomasYauClosedPaths
open ThomasYauLocal

abbrev Curve (c : ℝ) := {z : ℂ × ℂ // z.2^2 = (z.1+(c:ℂ))*(z.1^2+1)}

def hx (c t : ℝ) : ℝ := c*(t-1)

theorem horizontal_root_sq (c t : ℝ) (hc : 0 ≤ c) (ht : t ∈ Icc (0:ℝ) 1) :
    (horizontalF c (hx c t) : ℂ)^2 = (((hx c t:ℝ):ℂ)+(c:ℂ))*((((hx c t:ℝ):ℂ)^2)+1) := by
  have hxc : 0 ≤ hx c t+c := by unfold hx; nlinarith [mul_nonneg hc ht.1]
  have hp : 0 ≤ (hx c t+c)*(1+(hx c t)^2) := by positivity
  have h := Real.sq_sqrt hp
  unfold horizontalF
  simpa [mul_comm (1+(hx c t)^2),add_comm] using (congrArg (fun x:ℝ => (x:ℂ)) h)

def horizontal (c : ℝ) (hc : 0 ≤ c) (t : unitInterval) : Curve c :=
  ⟨((hx c t : ℝ), (horizontalF c (hx c t) : ℝ)),horizontal_root_sq c t hc t.property⟩

def up (c : ℝ) (hc : 0 ≤ c) (t : unitInterval) : Curve c :=
  ⟨((↑(t:ℝ) : ℂ)*Complex.I,verticalRoot c t),verticalRoot_sq c t hc t.property⟩

theorem continuous_horizontal (c : ℝ) (hc : 0 ≤ c) : Continuous (horizontal c hc) := by
  apply Continuous.subtype_mk
  unfold hx horizontalF
  fun_prop

theorem continuous_up (c : ℝ) (hc : 0 ≤ c) : Continuous (up c hc) := by
  apply Continuous.subtype_mk
  unfold verticalRoot upperRoot rootRe rootIm
  fun_prop

theorem common_endpoint (c : ℝ) (hc : 0 ≤ c) : horizontal c hc 1 = up c hc 0 := by
  apply Subtype.ext
  apply Prod.ext
  · simp [horizontal,up,hx]
  · have hr : rootRe c 0 = Real.sqrt c := by
      unfold rootRe
      rw [show c^2+0^2 = c^2 by ring,Real.sqrt_sq hc]
      congr 1
      ring
    have hi : rootIm c 0 = 0 := by
      unfold rootIm
      rw [show c^2+0^2 = c^2 by ring,Real.sqrt_sq hc]
      simp
    simp [horizontal,up,hx,horizontalF,verticalRoot,upperRoot,hr,hi]

def flip (c : ℝ) (z : Curve c) : Curve c :=
  ⟨(z.val.1,-z.val.2),by simpa using z.property⟩

theorem continuous_flip (c : ℝ) : Continuous (flip c) := by
  apply Continuous.subtype_mk
  fun_prop

theorem flip_start (c : ℝ) (hc : 0 ≤ c) : flip c (horizontal c hc 0) = horizontal c hc 0 := by
  apply Subtype.ext
  simp [flip,horizontal,hx,horizontalF]

theorem flip_end (c : ℝ) (hc : 0 ≤ c) : flip c (up c hc 1) = up c hc 1 := by
  apply Subtype.ext
  simp [flip,up,verticalRoot]

def pathOf {X : Type*} [TopologicalSpace X] (f : unitInterval → X) (h : Continuous f) : Path (f 0) (f 1) where
  toFun := f
  continuous_toFun := h
  source' := rfl
  target' := rfl

def upperPath (c : ℝ) (hc : 0 ≤ c) : Path (horizontal c hc 0) (up c hc 1) :=
  (pathOf (horizontal c hc) (continuous_horizontal c hc)).trans
    ((pathOf (up c hc) (continuous_up c hc)).cast (common_endpoint c hc) rfl)

def upperClosed (c : ℝ) (hc : 0 ≤ c) : Path (horizontal c hc 0) (horizontal c hc 0) :=
  (upperPath c hc).trans
    (((upperPath c hc).map (continuous_flip c)).symm.cast (flip_end c hc).symm (flip_start c hc).symm)

end ThomasYauClosedPaths
end
#print axioms ThomasYauClosedPaths.horizontal_root_sq
#print axioms ThomasYauClosedPaths.upperClosed


noncomputable section
open Set MeasureTheory
namespace ThomasYauClosedPaths

def conjugate (c : ℝ) (z : Curve c) : Curve c :=
  ⟨(starRingEnd ℂ z.val.1,starRingEnd ℂ z.val.2),by
    simpa using congrArg (fun x:ℂ => starRingEnd ℂ x) z.property⟩

theorem continuous_conjugate (c : ℝ) : Continuous (conjugate c) := by
  apply Continuous.subtype_mk
  have h₁ : Continuous (fun z : Curve c => z.val.1) := by fun_prop
  have h₂ : Continuous (fun z : Curve c => z.val.2) := by fun_prop
  exact (Complex.continuous_conj.comp h₁).prod_mk (Complex.continuous_conj.comp h₂)

theorem conjugate_start (c : ℝ) (hc : 0 ≤ c) : conjugate c (horizontal c hc 0) = horizontal c hc 0 := by
  apply Subtype.ext
  simp [conjugate,horizontal]

def lowerClosed (c : ℝ) (hc : 0 ≤ c) : Path (horizontal c hc 0) (horizontal c hc 0) :=
  ((upperClosed c hc).map (continuous_conjugate c)).cast (conjugate_start c hc).symm (conjugate_start c hc).symm

end ThomasYauClosedPaths
end
#print axioms ThomasYauClosedPaths.lowerClosed


noncomputable section
open Set MeasureTheory
namespace ThomasYauClosedPaths
open ThomasYauLocal

-- Segmentwise real contour integral on the explicit upper and conjugate lower
-- folded paths, followed by the sheet-flipped reverse paths.
def upperContourIntegral (c : ℝ) : ℝ :=
  (∫ x in -c..0, horizontalF c x) +
  (∫ t in (0:ℝ)..1, (verticalRoot c t*Complex.I).re) +
  (∫ t in (1:ℝ)..0, ((-verticalRoot c t)*Complex.I).re) +
  (∫ x in (0:ℝ)..(-c), -horizontalF c x)

def lowerContourIntegral (c : ℝ) : ℝ :=
  (∫ x in -c..0, horizontalF c x) +
  (∫ t in (0:ℝ)..1, (lowerRoot c t*(-Complex.I)).re) +
  (∫ t in (1:ℝ)..0, ((-lowerRoot c t)*(-Complex.I)).re) +
  (∫ x in (0:ℝ)..(-c), -horizontalF c x)

theorem reversed_sheet_integral (a b : ℝ) (f : ℝ → ℝ) :
    (∫ x in b..a, -f x) = ∫ x in a..b, f x := by
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_symm a b,neg_neg]

theorem upperContour_double (c : ℝ) : upperContourIntegral c =
  2*((∫ x in -c..0, horizontalF c x) +
     (∫ t in (0:ℝ)..1, (verticalRoot c t*Complex.I).re)) := by
  unfold upperContourIntegral
  simp_rw [neg_mul,Complex.neg_re]
  rw [reversed_sheet_integral,reversed_sheet_integral]
  ring

theorem lowerContour_double (c : ℝ) : lowerContourIntegral c =
  2*((∫ x in -c..0, horizontalF c x) +
     (∫ t in (0:ℝ)..1, (lowerRoot c t*(-Complex.I)).re)) := by
  unfold lowerContourIntegral
  simp_rw [neg_mul,Complex.neg_re]
  rw [reversed_sheet_integral,reversed_sheet_integral]
  ring

theorem both_closed_contour_integrals_zero : ∃ c ∈ Ioo (0:ℝ) 1,
    upperContourIntegral c = 0 ∧ lowerContourIntegral c = 0 := by
  obtain ⟨c,hc,hu,hl⟩ := both_path_period_roots
  refine ⟨c,hc,?_,?_⟩
  · rw [upperContour_double,hu,mul_zero]
  · rw [lowerContour_double,hl,mul_zero]

end ThomasYauClosedPaths
end
#print axioms ThomasYauClosedPaths.both_closed_contour_integrals_zero


noncomputable section
open Set MeasureTheory
namespace ThomasYauClosedPaths

def ScaledCurve (c s : ℝ) := {z : ℂ × ℂ // z.2^2 =
  (z.1+(c:ℂ)*(s:ℂ)^2)*(z.1^2+(s:ℂ)^4)}

-- Use an abbreviation so the inherited subtype topology elaborates.
abbrev Scaled (c s : ℝ) := {z : ℂ × ℂ // z.2^2 =
  (z.1+(c:ℂ)*(s:ℂ)^2)*(z.1^2+(s:ℂ)^4)}

def scale (c s : ℝ) (z : Curve c) : Scaled c s := by
  refine ⟨((s:ℂ)^2*z.val.1,(s:ℂ)^3*z.val.2),?_⟩
  change ((s:ℂ)^3*z.val.2)^2 =
    ((s:ℂ)^2*z.val.1+(c:ℂ)*(s:ℂ)^2)*(((s:ℂ)^2*z.val.1)^2+(s:ℂ)^4)
  calc
    _ = (s:ℂ)^6*z.val.2^2 := by ring
    _ = _ := by rw [z.property]; ring

theorem continuous_scale (c s : ℝ) : Continuous (scale c s) := by
  apply Continuous.subtype_mk
  fun_prop

def scaledUpper (c s : ℝ) (hc : 0 ≤ c) :
    Path (scale c s (horizontal c hc 0)) (scale c s (horizontal c hc 0)) :=
  (upperClosed c hc).map (continuous_scale c s)

def scaledLower (c s : ℝ) (hc : 0 ≤ c) :
    Path (scale c s (horizontal c hc 0)) (scale c s (horizontal c hc 0)) :=
  (lowerClosed c hc).map (continuous_scale c s)

-- Pointwise pullback of Re(y dx), with dx represented by the tangent complex derivative.
theorem scale_lambda (s : ℝ) (y dx : ℂ) :
    (((s:ℂ)^3*y)*((s:ℂ)^2*dx)).re = s^5*(y*dx).re := by
  rw [show ((s:ℂ)^3*y)*((s:ℂ)^2*dx) = (s:ℂ)^5*(y*dx) by ring]
  rw [← Complex.ofReal_pow]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

def chordUp (c t : ℝ) : ℂ := ((-c*(1-t):ℝ):ℂ)+(t:ℂ)*Complex.I

def chordDown (c t : ℝ) : ℂ := ((-c*(1-t):ℝ):ℂ)-(t:ℂ)*Complex.I

theorem chords_intersect_only_at_start (c t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (he : chordUp c t = chordDown c u) : t = 0 ∧ u = 0 := by
  have h := congrArg Complex.im he
  simp [chordUp,chordDown,Complex.mul_im] at h
  constructor <;> linarith

theorem upper_chord_no_branch_interior (c t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    chordUp c t ≠ -(c:ℂ) ∧ chordUp c t ≠ Complex.I ∧ chordUp c t ≠ -Complex.I := by
  constructor
  · intro h
    have h' := congrArg Complex.im h
    simp [chordUp,Complex.mul_im] at h'
    linarith [ht.1]
  constructor
  · intro h
    have h' := congrArg Complex.im h
    simp [chordUp,Complex.mul_im] at h'
    linarith [ht.2]
  · intro h
    have h' := congrArg Complex.im h
    simp [chordUp,Complex.mul_im] at h'
    linarith [ht.1]

theorem lower_chord_no_branch_interior (c t : ℝ) (ht : t ∈ Ioo (0:ℝ) 1) :
    chordDown c t ≠ -(c:ℂ) ∧ chordDown c t ≠ Complex.I ∧ chordDown c t ≠ -Complex.I := by
  constructor
  · intro h
    have h' := congrArg Complex.im h
    simp [chordDown,Complex.mul_im] at h'
    linarith [ht.1]
  constructor
  · intro h
    have h' := congrArg Complex.im h
    simp [chordDown,Complex.mul_im] at h'
    linarith [ht.1]
  · intro h
    have h' := congrArg Complex.im h
    simp [chordDown,Complex.mul_im] at h'
    linarith [ht.2]

end ThomasYauClosedPaths
end
#print axioms ThomasYauClosedPaths.scaledUpper
#print axioms ThomasYauClosedPaths.scaledLower
#print axioms ThomasYauClosedPaths.scale_lambda
#print axioms ThomasYauClosedPaths.chords_intersect_only_at_start
#print axioms ThomasYauClosedPaths.upper_chord_no_branch_interior
#print axioms ThomasYauClosedPaths.lower_chord_no_branch_interior


noncomputable section
open Set
namespace ThomasYauProjection

def Q (c : ℝ) (x : ℂ) : ℂ := (x+(c:ℂ))*(x^2+1)

theorem Q_factor (c : ℝ) (x : ℂ) : Q c x = (x+(c:ℂ))*(x-Complex.I)*(x+Complex.I) := by
  have hh : (x-Complex.I)*(x+Complex.I)=x^2+1 := by
    calc
      _ = x^2-Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  rw [mul_assoc,hh,Q]

theorem Q_zero_iff (c : ℝ) (x : ℂ) : Q c x=0 ↔ x=-(c:ℂ) ∨ x=Complex.I ∨ x= -Complex.I := by
  rw [Q_factor,mul_eq_zero,mul_eq_zero]
  constructor
  · rintro ((h|h)|h)
    · left; linear_combination h
    · right; left; exact sub_eq_zero.mp h
    · right; right; linear_combination h
  · rintro (h|h|h)
    · left; left; rw [h]; ring
    · left; right; rw [h]; ring
    · right; rw [h]; ring

theorem single_fiber_at_branch (c : ℝ) (x : ℂ) (hx : Q c x = 0) :
    {y : ℂ | y^2 = Q c x} = {0} := by
  ext y
  simp [hx]

theorem square_fiber_exact (w y : ℂ) : y^2=w^2 ↔ y=w ∨ y= -w := by
  constructor
  · intro h
    have hmul : (y-w)*(y+w)=0 := by linear_combination h
    rcases mul_eq_zero.mp hmul with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · right; linear_combination h
  · rintro (h|h) <;> rw [h] <;> ring

def root (z : ℂ) := z ^ ((2:ℂ)⁻¹)

theorem root_sq (z : ℂ) : root z ^ 2 = z := by
  exact Complex.cpow_ofNat_inv_pow z 2

theorem two_fiber_off_branch (c : ℝ) (x : ℂ) (hx : Q c x ≠ 0) :
    ∃ w : ℂ, w ≠ -w ∧ {y : ℂ | y^2 = Q c x} = {w,-w} := by
  let w := root (Q c x)
  have hw : w^2=Q c x := root_sq _
  have hn : w ≠ 0 := by intro h; rw [h] at hw; simp at hw; exact hx hw.symm
  refine ⟨w,?_,?_⟩
  · intro h
    have hh : (2:ℂ)*w=0 := by linear_combination h
    exact hn ((mul_eq_zero.mp hh).resolve_left (by norm_num))
  · ext y
    simp only [Set.mem_setOf_eq,Set.mem_insert_iff,Set.mem_singleton_iff]
    rw [← hw,square_fiber_exact]

-- Actual two local continuous branches, not merely existence of square roots.
theorem local_two_continuous_sheets (c : ℝ) (x₀ : ℂ) (h₀ : Q c x₀ ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : ℂ → ℂ,
      ContinuousOn f U ∧ ∀ x ∈ U,
        f x ≠ -f x ∧ (f x)^2 = Q c x ∧
        ∀ y, y^2=Q c x ↔ y=f x ∨ y= -f x := by
  let ratio : ℂ → ℂ := fun x => Q c x / Q c x₀
  let U : Set ℂ := {x | 0 < (ratio x).re}
  let f : ℂ → ℂ := fun x => root (Q c x₀)*root (ratio x)
  have hr : Continuous ratio := by unfold ratio Q; fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hr)
  have hx0 : x₀ ∈ U := by change 0 < (Q c x₀ / Q c x₀).re; simp [h₀]
  refine ⟨U,hU,hx0,f,?_,?_⟩
  · intro x hx
    have hslit : ratio x ∈ Complex.slitPlane := Or.inl hx
    have hcont : ContinuousAt root (ratio x) := continuousAt_cpow_const hslit
    exact (continuousAt_const.mul (hcont.comp hr.continuousAt)).continuousWithinAt
  · intro x hx
    have hsq : (f x)^2 = Q c x := by
      unfold f ratio
      rw [mul_pow,root_sq,root_sq,mul_div_cancel₀ _ h₀]
    have hq : Q c x ≠ 0 := by
      intro hz
      change 0 < (Q c x/Q c x₀).re at hx
      rw [hz,zero_div] at hx
      simpa using hx
    have hne : f x ≠ 0 := by intro hz; rw [hz] at hsq; simp at hsq; exact hq hsq.symm
    refine ⟨?_,hsq,?_⟩
    · intro h
      have hh : (2:ℂ)*f x=0 := by linear_combination h
      exact hne ((mul_eq_zero.mp hh).resolve_left (by norm_num))
    · intro y
      rw [← hsq,square_fiber_exact]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.Q_zero_iff
#print axioms ThomasYauProjection.single_fiber_at_branch
#print axioms ThomasYauProjection.two_fiber_off_branch
#print axioms ThomasYauProjection.local_two_continuous_sheets


noncomputable section
open Set
namespace ThomasYauProjection
open ThomasYauClosedPaths

abbrev Over (c : ℝ) (U : Set ℂ) := {p : Curve c // p.val.1 ∈ U}

def sheetSet (c : ℝ) (U : Set ℂ) (f : ℂ → ℂ) : Set (Over c U) :=
  {p | p.val.val.2 = f p.val.val.1}

def projection (c : ℝ) (U : Set ℂ) (p : Over c U) : U := ⟨p.val.val.1,p.property⟩

theorem continuous_projection (c : ℝ) (U : Set ℂ) : Continuous (projection c U) := by
  apply Continuous.subtype_mk
  fun_prop

def sheetHomeo (c : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f U)
    (hsq : ∀ x ∈ U, (f x)^2=Q c x) : sheetSet c U f ≃ₜ U where
  toFun := fun z => projection c U z.val
  invFun := fun x => ⟨⟨⟨(x.val,f x.val),hsq x.val x.property⟩,x.property⟩,rfl⟩
  left_inv := by
    intro z
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · exact z.property.symm
  right_inv := by intro x; apply Subtype.ext; rfl
  continuous_toFun := (continuous_projection c U).comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prod_mk (continuousOn_iff_continuous_restrict.mp hf)

theorem sheet_closed (c : ℝ) (U : Set ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f U) :
    IsClosed (sheetSet c U f) := by
  have h₁ : Continuous (fun p : Over c U => p.val.val.2) := by fun_prop
  have h₂ : Continuous (fun p : Over c U => f p.val.val.1) :=
    (continuousOn_iff_continuous_restrict.mp hf).comp (continuous_projection c U)
  exact isClosed_eq h₁ h₂

theorem actual_local_sheet_homeos (c : ℝ) (x₀ : ℂ) (h₀ : Q c x₀ ≠ 0) :
    ∃ U : Set ℂ, IsOpen U ∧ x₀ ∈ U ∧ ∃ f : ℂ → ℂ,
      IsOpen (sheetSet c U f) ∧ IsOpen (sheetSet c U (fun x => -f x)) ∧
      Disjoint (sheetSet c U f) (sheetSet c U (fun x => -f x)) ∧
      sheetSet c U f ∪ sheetSet c U (fun x => -f x) = univ ∧
      Nonempty (sheetSet c U f ≃ₜ U) ∧ Nonempty (sheetSet c U (fun x => -f x) ≃ₜ U) := by
  obtain ⟨U,hU,hx,f,hf,hfiber⟩ := local_two_continuous_sheets c x₀ h₀
  have hnf : ContinuousOn (fun x => -f x) U := hf.neg
  have hsq : ∀ x ∈ U, (f x)^2=Q c x := fun x hx => (hfiber x hx).2.1
  have hnsq : ∀ x ∈ U, (-f x)^2=Q c x := by
    intro x hx
    simpa using hsq x hx
  have hcomp : (sheetSet c U f)ᶜ = sheetSet c U (fun x => -f x) := by
    ext p
    change (¬ p.val.val.2 = f p.val.val.1) ↔ p.val.val.2 = -f p.val.val.1
    have hfib := hfiber p.val.val.1 p.property
    have hp := (hfib.2.2 p.val.val.2).mp p.val.property
    constructor
    · intro h; exact hp.resolve_left h
    · intro h he; exact hfib.1 (he.symm.trans h)
  have openP : IsOpen (sheetSet c U f) := by
    have h := (sheet_closed c U (fun x => -f x) hnf).isOpen_compl
    rw [← hcomp,compl_compl] at h
    exact h
  have openN : IsOpen (sheetSet c U (fun x => -f x)) := by rw [← hcomp]; exact (sheet_closed c U f hf).isOpen_compl
  refine ⟨U,hU,hx,f,openP,openN,?_,?_,⟨sheetHomeo c U f hf hsq⟩,⟨sheetHomeo c U (fun x => -f x) hnf hnsq⟩⟩
  · rw [←hcomp]; exact disjoint_compl_right
  · rw [←hcomp]; exact union_compl_self _

end ThomasYauProjection
end
#print axioms ThomasYauProjection.sheetHomeo
#print axioms ThomasYauProjection.actual_local_sheet_homeos


noncomputable section
open Set
namespace ThomasYauProjection

-- Actual local squared coordinate at x=-c, the common branch endpoint for the two chords.
theorem common_branch_square_model (c : ℝ) :
    ∃ U : Set ℂ, IsOpen U ∧ -(c:ℂ) ∈ U ∧ ∃ g : ℂ → ℂ,
      ContinuousOn g U ∧ ∀ x ∈ U, g x ≠ 0 ∧ (g x)^2=x^2+1 ∧
        ∀ y : ℂ, y^2=Q c x ↔ (y/g x)^2=x+(c:ℂ) := by
  let R : ℂ → ℂ := fun x => x^2+1
  let a : ℂ := -(c:ℂ)
  have ha : R a ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp [R,a,pow_two,Complex.mul_re] at h'
    nlinarith [sq_nonneg c]
  let ratio : ℂ → ℂ := fun x => R x/R a
  let U : Set ℂ := {x | 0 < (ratio x).re}
  let g : ℂ → ℂ := fun x => root (R a)*root (ratio x)
  have hr : Continuous ratio := by unfold ratio R; fun_prop
  have hU : IsOpen U := isOpen_lt continuous_const (Complex.continuous_re.comp hr)
  have hmem : a ∈ U := by change 0 < (R a/R a).re; simp [ha]
  refine ⟨U,hU,hmem,g,?_,?_⟩
  · intro x hx
    have hslit : ratio x ∈ Complex.slitPlane := Or.inl hx
    have hcont : ContinuousAt root (ratio x) := continuousAt_cpow_const hslit
    exact (continuousAt_const.mul (hcont.comp hr.continuousAt)).continuousWithinAt
  · intro x hx
    have hs : (g x)^2=R x := by unfold g ratio; rw [mul_pow,root_sq,root_sq,mul_div_cancel₀ _ ha]
    have hR : R x ≠ 0 := by
      intro h
      change 0 < (R x/R a).re at hx
      rw [h,zero_div] at hx
      simpa using hx
    have hg : g x ≠ 0 := by intro h; rw [h] at hs; simp at hs; exact hR hs.symm
    refine ⟨hg,hs,?_⟩
    intro y
    rw [div_pow,hs,Q,div_eq_iff hR]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.common_branch_square_model


noncomputable section
open Set
namespace ThomasYauProjection
open ThomasYauClosedPaths

abbrev SquareDomain (c : ℝ) (U : Set ℂ) := {w : ℂ // w^2-(c:ℂ) ∈ U}

def branchCoordinate (c : ℝ) (U : Set ℂ) (g : ℂ → ℂ)
    (hg : ContinuousOn g U)
    (hs : ∀ x∈U, g x≠0 ∧ (g x)^2=x^2+1 ∧ ∀ y:ℂ, y^2=Q c x ↔ (y/g x)^2=x+(c:ℂ)) :
    Over c U ≃ₜ SquareDomain c U where
  toFun := fun p => ⟨p.val.val.2 / g p.val.val.1,by
    have h := ((hs p.val.val.1 p.property).2.2 p.val.val.2).mp p.val.property
    rw [h,add_sub_cancel_right]; exact p.property⟩
  invFun := fun w => ⟨⟨(w.val^2-(c:ℂ), w.val*g (w.val^2-(c:ℂ))),by
    have hh := hs (w.val^2-(c:ℂ)) w.property
    apply (hh.2.2 _).mpr
    rw [mul_div_cancel_right₀ _ hh.1,sub_add_cancel]⟩,w.property⟩
  left_inv := by
    intro p
    have hh := hs p.val.val.1 p.property
    have he := (hh.2.2 p.val.val.2).mp p.val.property
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change (p.val.val.2/g p.val.val.1)^2-(c:ℂ)=p.val.val.1
      rw [he,add_sub_cancel_right]
    · change (p.val.val.2/g p.val.val.1)*g ((p.val.val.2/g p.val.val.1)^2-(c:ℂ))=p.val.val.2
      rw [he,add_sub_cancel_right,div_mul_cancel₀ _ hh.1]
  right_inv := by
    intro w
    apply Subtype.ext
    change (w.val*g (w.val^2-(c:ℂ)))/g (w.val^2-(c:ℂ))=w.val
    exact mul_div_cancel_right₀ _ (hs _ w.property).1
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hy : Continuous (fun p : Over c U => p.val.val.2) := by fun_prop
    have hg' : Continuous (fun p : Over c U => g p.val.val.1) :=
      (continuousOn_iff_continuous_restrict.mp hg).comp (continuous_projection c U)
    exact hy.div hg' (fun p => (hs _ p.property).1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hb : Continuous (fun w : SquareDomain c U => (⟨w.val^2-(c:ℂ),w.property⟩ : U)) := by
      apply Continuous.subtype_mk
      fun_prop
    have hx : Continuous (fun w : SquareDomain c U => w.val^2-(c:ℂ)) := by fun_prop
    have hg' : Continuous (fun w : SquareDomain c U => g (w.val^2-(c:ℂ))) :=
      (continuousOn_iff_continuous_restrict.mp hg).comp hb
    exact hx.prod_mk (continuous_subtype_val.mul hg')

theorem branchCoordinate_projection (c : ℝ) (U : Set ℂ) (g : ℂ → ℂ)
    (hg : ContinuousOn g U)
    (hs : ∀ x∈U, g x≠0 ∧ (g x)^2=x^2+1 ∧ ∀ y:ℂ, y^2=Q c x ↔ (y/g x)^2=x+(c:ℂ))
    (p : Over c U) : ((branchCoordinate c U g hg hs p).val)^2 = p.val.val.1+(c:ℂ) :=
  ((hs p.val.val.1 p.property).2.2 p.val.val.2).mp p.val.property

theorem actual_common_branch_homeo (c : ℝ) :
    ∃ U : Set ℂ, IsOpen U ∧ -(c:ℂ)∈U ∧ ∃ h : Over c U ≃ₜ SquareDomain c U,
      ∀ p, ((h p).val)^2=p.val.val.1+(c:ℂ) := by
  obtain ⟨U,hU,ha,g,hg,hs⟩ := common_branch_square_model c
  exact ⟨U,hU,ha,branchCoordinate c U g hg hs,branchCoordinate_projection c U g hg hs⟩

-- The two actual straight-chord directions under this local squared coordinate
-- are never real multiples (transverse real lines in the w-plane).
theorem chord_lift_transverse (c : ℝ) (u v : ℂ) (hu : u^2=(c:ℂ)+Complex.I)
    (hv : v^2=(c:ℂ)-Complex.I) : ∀ r : ℝ, u ≠ (r:ℂ)*v := by
  intro r h
  have he : (c:ℂ)+Complex.I=(r:ℂ)^2*((c:ℂ)-Complex.I) := by
    rw [←hu,←hv,h,mul_pow]
  have hi := congrArg Complex.im he
  simp [pow_two,Complex.mul_im,Complex.mul_re] at hi
  nlinarith [sq_nonneg r]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.branchCoordinate
#print axioms ThomasYauProjection.actual_common_branch_homeo
#print axioms ThomasYauProjection.chord_lift_transverse


noncomputable section
open Set
namespace ThomasYauProjection
open ThomasYauClosedPaths

def Rect (c : ℝ) : Set ℂ := {z | -c ≤ z.re ∧ z.re ≤ 0 ∧ 0 ≤ z.im ∧ z.im ≤ 1}

def rectRoot (c : ℝ) (x : ℂ) : ℂ :=
  -Complex.I * root (x+(c:ℂ)) * root (Complex.I-x) * root (x+Complex.I)

theorem rectRoot_sq (c : ℝ) (x : ℂ) : rectRoot c x ^ 2 = Q c x := by
  unfold rectRoot
  rw [mul_pow,mul_pow,mul_pow,root_sq,root_sq,root_sq]
  have hi : (-Complex.I)^2 = -1 := by rw [neg_sq,Complex.I_sq]
  rw [hi]
  unfold Q
  linear_combination -(x+(c:ℂ))*Complex.I_sq

theorem root_cont_at {z : ℂ} (hz : 0 ≤ z.re ∨ z.im ≠ 0) : ContinuousAt root z := by
  apply Complex.continuousAt_cpow_const_of_re_pos hz
  norm_num [Complex.inv_re,Complex.normSq]

theorem rectRoot_cont (c : ℝ) : ContinuousOn (rectRoot c) (Rect c) := by
  have h₁ : ContinuousOn (fun x : ℂ => root (x+(c:ℂ))) (Rect c) := by
    intro x hx
    have hh : 0 ≤ (x+(c:ℂ)).re := by simp; linarith [hx.1]
    have hx' : ContinuousAt root ((fun z : ℂ => z+(c:ℂ)) x) := root_cont_at (Or.inl hh)
    have hg' : ContinuousAt (fun z:ℂ=>z+(c:ℂ)) x := by fun_prop
    exact (ContinuousAt.comp' (f := fun z:ℂ=>z+(c:ℂ)) (g := root) hx' hg').continuousWithinAt
  have h₂ : ContinuousOn (fun x : ℂ => root (Complex.I-x)) (Rect c) := by
    intro x hx
    have hh : 0 ≤ (Complex.I-x).re := by simp; exact hx.2.1
    exact ((root_cont_at (Or.inl hh)).comp (by fun_prop : ContinuousAt (fun z:ℂ=>Complex.I-z) x)).continuousWithinAt
  have h₃ : ContinuousOn (fun x : ℂ => root (x+Complex.I)) (Rect c) := by
    intro x hx
    have hh : (x+Complex.I).im ≠ 0 := by simp; linarith [hx.2.2.1]
    have hx' : ContinuousAt root ((fun z : ℂ => z+Complex.I) x) := root_cont_at (Or.inr hh)
    have hg' : ContinuousAt (fun z:ℂ=>z+Complex.I) x := by fun_prop
    exact (ContinuousAt.comp' (f := fun z:ℂ=>z+Complex.I) (g := root) hx' hg').continuousWithinAt
  exact ((continuousOn_const.mul h₁).mul h₂).mul h₃

def xHom (c r t : ℝ) : ℂ :=
  ((-c*((1-r)*max (1-2*t) 0+r*(1-t)):ℝ):ℂ) +
  (((1-r)*max (2*t-1) 0+r*t:ℝ):ℂ)*Complex.I

theorem xHom_rect (c r t : ℝ) (hc : 0 ≤ c) (hr : r ∈ Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    xHom c r t ∈ Rect c := by
  have a0 : 0 ≤ max (1-2*t) 0 := le_max_right _ _
  have a1 : max (1-2*t) 0 ≤ 1 := max_le (by linarith [ht.1]) (by norm_num)
  have b0 : 0 ≤ max (2*t-1) 0 := le_max_right _ _
  have b1 : max (2*t-1) 0 ≤ 1 := max_le (by linarith [ht.2]) (by norm_num)
  have r0 : 0 ≤ 1-r := by linarith [hr.2]
  have t0 : 0 ≤ 1-t := by linarith [ht.2]
  have t1 : 1-t ≤ 1 := by linarith [ht.1]
  have A0 : 0 ≤ (1-r)*max (1-2*t) 0+r*(1-t) := add_nonneg (mul_nonneg r0 a0) (mul_nonneg hr.1 t0)
  have A1 : (1-r)*max (1-2*t) 0+r*(1-t) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left a1 r0,mul_le_mul_of_nonneg_left t1 hr.1]
  have B0 : 0 ≤ (1-r)*max (2*t-1) 0+r*t := add_nonneg (mul_nonneg r0 b0) (mul_nonneg hr.1 ht.1)
  have B1 : (1-r)*max (2*t-1) 0+r*t ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left b1 r0,mul_le_mul_of_nonneg_left ht.2 hr.1]
  change -c ≤ (xHom c r t).re ∧ (xHom c r t).re ≤ 0 ∧ 0 ≤ (xHom c r t).im ∧ (xHom c r t).im ≤ 1
  simp only [xHom,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_add,add_zero,sub_self]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left A1 hc],by nlinarith [mul_nonneg hc A0],B0,B1⟩

def liftedHom (c : ℝ) (hc : 0 ≤ c) (p : unitInterval × unitInterval) : Curve c :=
  ⟨(xHom c p.1 p.2,rectRoot c (xHom c p.1 p.2)),rectRoot_sq c _⟩

theorem liftedHom_cont (c : ℝ) (hc : 0 ≤ c) : Continuous (liftedHom c hc) := by
  have hx : Continuous (fun p : unitInterval×unitInterval => xHom c p.1 p.2) := by unfold xHom; fun_prop
  have hy : Continuous (fun p : unitInterval×unitInterval => rectRoot c (xHom c p.1 p.2)) := by
    apply continuous_iff_continuousOn_univ.mpr
    exact (rectRoot_cont c).comp hx.continuousOn (fun p _ => xHom_rect c p.1 p.2 hc p.1.property p.2.property)
  apply Continuous.subtype_mk
  exact hx.prod_mk hy

end ThomasYauProjection
end
#print axioms ThomasYauProjection.rectRoot_sq
#print axioms ThomasYauProjection.liftedHom_cont


noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths

theorem xHom_start (c r : ℝ) : xHom c r 0 = -(c:ℂ) := by
  simp [xHom]

theorem xHom_end (c r : ℝ) : xHom c r 1 = Complex.I := by
  simp [xHom]
  push_cast
  ring

theorem xHom_chord (c t : ℝ) : xHom c 1 t = chordUp c t := by
  simp [xHom,chordUp]

theorem xHom_fold_left (c t : ℝ) (ht : t ≤ 1/2) :
    xHom c 0 t = ((-c*(1-2*t):ℝ):ℂ) := by
  simp [xHom,max_eq_left (by linarith : 0≤1-2*t),max_eq_right (by linarith : 2*t-1≤0)]

theorem xHom_fold_right (c t : ℝ) (ht : 1/2 ≤ t) :
    xHom c 0 t = ((2*t-1:ℝ):ℂ)*Complex.I := by
  simp [xHom,max_eq_right (by linarith : 1-2*t≤0),max_eq_left (by linarith : 0≤2*t-1)]

theorem liftedHom_start (c : ℝ) (hc : 0≤c) (r : unitInterval) :
    (liftedHom c hc (r,0)).val = (-(c:ℂ),0) := by
  change (xHom c r 0,rectRoot c (xHom c r 0)) = _
  rw [xHom_start]
  have he : rectRoot c (-(c:ℂ)) ^ 2 = 0 :=
    (rectRoot_sq c _).trans ((Q_zero_iff c _).mpr (Or.inl rfl))
  rw [pow_eq_zero he]

theorem liftedHom_end (c : ℝ) (hc : 0≤c) (r : unitInterval) :
    (liftedHom c hc (r,1)).val = (Complex.I,0) := by
  change (xHom c r 1,rectRoot c (xHom c r 1)) = _
  rw [xHom_end]
  have he : rectRoot c Complex.I ^ 2 = 0 :=
    (rectRoot_sq c _).trans ((Q_zero_iff c _).mpr (Or.inr (Or.inl rfl)))
  rw [pow_eq_zero he]
end ThomasYauProjection
end
#print axioms ThomasYauProjection.xHom_chord
#print axioms ThomasYauProjection.xHom_fold_left
#print axioms ThomasYauProjection.xHom_fold_right
#print axioms ThomasYauProjection.liftedHom_start
#print axioms ThomasYauProjection.liftedHom_end

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths ThomasYauLocal Set

theorem old_fold_projection (c : ℝ) (hc : 0≤c) (t : unitInterval) :
    (upperPath c hc t).val.1 = xHom c 0 t := by
  unfold upperPath
  rw [Path.trans_apply]
  split_ifs with ht
  · rw [xHom_fold_left c t ht]
    change ((hx c (2*(t:ℝ)):ℝ):ℂ) = _
    push_cast
    unfold hx
    push_cast
    ring
  · rw [xHom_fold_right c t (le_of_lt (lt_of_not_ge ht))]
    rfl

theorem fold_avoids_branch (c : ℝ) (hc : 0<c) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    Q c (xHom c 0 t) ≠ 0 := by
  intro H
  rcases (Q_zero_iff c _).mp H with h|h|h
  · by_cases u : t ≤ 1/2
    · rw [xHom_fold_left c t u] at h
      have hh := congrArg Complex.re h
      simp at hh
      nlinarith [mul_pos hc ht.1]
    · rw [xHom_fold_right c t (le_of_lt (lt_of_not_ge u))] at h
      have hh := congrArg Complex.re h
      simp [Complex.mul_re] at hh
      linarith
  · by_cases u : t ≤ 1/2
    · rw [xHom_fold_left c t u] at h
      have hh := congrArg Complex.im h
      simp at hh
    · rw [xHom_fold_right c t (le_of_lt (lt_of_not_ge u))] at h
      have hh := congrArg Complex.im h
      simp [Complex.mul_im] at hh
      linarith [ht.2]
  · by_cases u : t ≤ 1/2
    · rw [xHom_fold_left c t u] at h
      have hh := congrArg Complex.im h
      simp at hh
    · rw [xHom_fold_right c t (le_of_lt (lt_of_not_ge u))] at h
      have hh := congrArg Complex.im h
      simp [Complex.mul_im] at hh
      linarith

theorem actual_fold_sheet_sign (c : ℝ) (hc : 0<c) :
    (∀ t : unitInterval, t ∈ Ioo (0:unitInterval) 1 →
      (liftedHom c hc.le (0,t)).val.2 = (upperPath c hc.le t).val.2) ∨
    (∀ t : unitInterval, t ∈ Ioo (0:unitInterval) 1 →
      (liftedHom c hc.le (0,t)).val.2 = -(upperPath c hc.le t).val.2) := by
  let f : unitInterval→ℂ := fun t => (liftedHom c hc.le (0,t)).val.2
  let g : unitInterval→ℂ := fun t => (upperPath c hc.le t).val.2
  let S := Ioo (0:unitInterval) 1
  have hf : Continuous f := by
    dsimp [f]
    exact continuous_snd.comp (continuous_subtype_val.comp ((liftedHom_cont c hc.le).comp (continuous_const.prodMk continuous_id)))
  have hg : Continuous g := continuous_snd.comp (continuous_subtype_val.comp (upperPath c hc.le).continuous)
  have hs : EqOn (f^2) (g^2) S := by
    intro t ht
    change (liftedHom c hc.le (0,t)).val.2^2 = (upperPath c hc.le t).val.2^2
    rw [(upperPath c hc.le t).property,old_fold_projection c hc.le t]
    exact rectRoot_sq c _
  have hn : ∀ {t : unitInterval}, t∈S → g t ≠ 0 := by
    intro t ht he
    have hb := (upperPath c hc.le t).property
    change (upperPath c hc.le t).val.2 = 0 at he
    rw [he,old_fold_projection c hc.le t] at hb
    have hq : Q c (xHom c 0 t) = 0 := by simpa [Q] using hb.symm
    exact fold_avoids_branch c hc t ⟨ht.1,ht.2⟩ hq
  have hS : IsPreconnected S := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have hi : ((↑) : unitInterval→ℝ) '' S = Ioo (0:ℝ) 1 := by
      ext x
      constructor
      · rintro ⟨t,ht,rfl⟩
        exact ⟨ht.1, ht.2⟩
      · intro hx
        exact ⟨⟨x, hx.1.le, hx.2.le⟩,⟨hx.1,hx.2⟩,rfl⟩
    rw [hi]
    exact isPreconnected_Ioo
  exact hS.eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn hs hn
end ThomasYauProjection
end
#print axioms ThomasYauProjection.old_fold_projection
#print axioms ThomasYauProjection.fold_avoids_branch
#print axioms ThomasYauProjection.actual_fold_sheet_sign

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths ThomasYauLocal Set

def liftPath (c : ℝ) (hc : 0≤c) (r : unitInterval) :
    Path (horizontal c hc 0) (up c hc 1) where
  toFun t := liftedHom c hc (r,t)
  continuous_toFun := (liftedHom_cont c hc).comp (continuous_const.prodMk continuous_id)
  source' := by
    apply Subtype.ext
    rw [liftedHom_start]
    simp [horizontal,hx,horizontalF]
  target' := by
    apply Subtype.ext
    rw [liftedHom_end]
    simp [up,verticalRoot]

def liftPathHom (c : ℝ) (hc : 0≤c) :
    Path.Homotopy (liftPath c hc 0) (liftPath c hc 1) where
  toFun := liftedHom c hc
  continuous_toFun := liftedHom_cont c hc
  map_zero_left := fun _ => rfl
  map_one_left := fun _ => rfl
  prop' r t ht := by
    rcases ht with h|h
    · rw [h]
      exact (liftPath c hc r).source.trans (liftPath c hc 0).source.symm
    · rw [Set.mem_singleton_iff] at h
      rw [h]
      exact (liftPath c hc r).target.trans (liftPath c hc 0).target.symm

def flipPath (c : ℝ) (hc : 0≤c) (p : Path (horizontal c hc 0) (up c hc 1)) :
    Path (horizontal c hc 0) (up c hc 1) :=
  (p.map (continuous_flip c)).cast (flip_start c hc).symm (flip_end c hc).symm

theorem lift_fold_path_sign (c : ℝ) (hc : 0<c) :
    liftPath c hc.le 0 = upperPath c hc.le ∨
    liftPath c hc.le 0 = flipPath c hc.le (upperPath c hc.le) := by
  rcases actual_fold_sheet_sign c hc with h|h
  · left
    ext : 1
    funext t
    by_cases h0 : t=0
    · rw [h0,Path.source,Path.source]
    by_cases h1 : t=1
    · rw [h1,Path.target,Path.target]
    apply Subtype.ext
    apply Prod.ext
    · exact (old_fold_projection c hc.le t).symm
    · exact h t ⟨lt_of_le_of_ne (by exact t.property.1) (Ne.symm h0), lt_of_le_of_ne (by exact t.property.2) h1⟩
  · right
    ext : 1
    funext t
    by_cases h0 : t=0
    · rw [h0,Path.source,Path.source]
    by_cases h1 : t=1
    · rw [h1,Path.target,Path.target]
    apply Subtype.ext
    apply Prod.ext
    · exact (old_fold_projection c hc.le t).symm
    · exact h t ⟨lt_of_le_of_ne (by exact t.property.1) (Ne.symm h0), lt_of_le_of_ne (by exact t.property.2) h1⟩

def endpointCastHom {X : Type*} [TopologicalSpace X] {a b a' b' : X} {p q : Path a b}
    (H : p.Homotopy q) (ha : a'=a) (hb : b'=b) : (p.cast ha hb).Homotopy (q.cast ha hb) := by
  cases ha
  cases hb
  exact H

def doublePath (c : ℝ) (hc : 0≤c) (p : Path (horizontal c hc 0) (up c hc 1)) :
    Path (horizontal c hc 0) (horizontal c hc 0) :=
  p.trans (flipPath c hc p).symm

def doubleHom (c : ℝ) (hc : 0≤c) {p q : Path (horizontal c hc 0) (up c hc 1)}
    (H : p.Homotopy q) : (doublePath c hc p).Homotopy (doublePath c hc q) := by
  let Hflip := endpointCastHom (H.map ⟨flip c,continuous_flip c⟩)
    (flip_start c hc).symm (flip_end c hc).symm
  exact H.hcomp Hflip.symm₂

theorem old_upper_double (c : ℝ) (hc : 0≤c) :
    upperClosed c hc = doublePath c hc (upperPath c hc) := by
  rfl

theorem actual_closed_double_hom (c : ℝ) (hc : 0<c) :
   (doublePath c hc.le (upperPath c hc.le)).Homotopic (doublePath c hc.le (liftPath c hc.le 1)) ∨
   (doublePath c hc.le (flipPath c hc.le (upperPath c hc.le))).Homotopic (doublePath c hc.le (liftPath c hc.le 1)) := by
  rcases lift_fold_path_sign c hc with h|h
  · left
    have H := liftPathHom c hc.le
    rw [h] at H
    exact ⟨doubleHom c hc.le H⟩
  · right
    have H := liftPathHom c hc.le
    rw [h] at H
    exact ⟨doubleHom c hc.le H⟩
end ThomasYauProjection
end
#print axioms ThomasYauProjection.liftPathHom
#print axioms ThomasYauProjection.lift_fold_path_sign
#print axioms ThomasYauProjection.actual_closed_double_hom

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths ThomasYauLocal Set

theorem flipPath_invol (c : ℝ) (hc : 0≤c) (p : Path (horizontal c hc 0) (up c hc 1)) :
    flipPath c hc (flipPath c hc p) = p := by
  ext : 1
  funext t
  apply Subtype.ext
  simp [flipPath,ThomasYauClosedPaths.flip]

theorem double_flip_reverse (c : ℝ) (hc : 0≤c) (p : Path (horizontal c hc 0) (up c hc 1)) :
    doublePath c hc (flipPath c hc p) = (doublePath c hc p).symm := by
  simp [doublePath,flipPath_invol,Path.trans_symm]

def upperChordLoop (c : ℝ) (hc : 0≤c) := doublePath c hc (liftPath c hc 1)

def lowerChordLoop (c : ℝ) (hc : 0≤c) : Path (horizontal c hc 0) (horizontal c hc 0) :=
  ((upperChordLoop c hc).map (continuous_conjugate c)).cast (conjugate_start c hc).symm (conjugate_start c hc).symm

theorem chord_lift_proj (c : ℝ) (hc : 0≤c) (t : unitInterval) :
    ((liftPath c hc 1) t).val.1 = chordUp c t := xHom_chord c t

theorem upper_chord_loop_proj (c : ℝ) (hc : 0≤c) (t : unitInterval) :
    ∃ s : unitInterval, (upperChordLoop c hc t).val.1 = chordUp c s := by
  unfold upperChordLoop doublePath
  rw [Path.trans_apply]
  split_ifs with ht
  · exact ⟨_,chord_lift_proj c hc _⟩
  · rw [Path.symm_apply]
    exact ⟨_,chord_lift_proj c hc _⟩

theorem conj_chord_up (c t : ℝ) : starRingEnd ℂ (chordUp c t) = chordDown c t := by
  simp [chordUp,chordDown,sub_eq_add_neg]

theorem lower_chord_loop_proj (c : ℝ) (hc : 0≤c) (t : unitInterval) :
    ∃ s : unitInterval, (lowerChordLoop c hc t).val.1 = chordDown c s := by
  obtain ⟨s,hs⟩ := upper_chord_loop_proj c hc t
  refine ⟨s,?_⟩
  change starRingEnd ℂ (upperChordLoop c hc t).val.1 = _
  rw [hs,conj_chord_up]

theorem chord_loop_only_cross (c : ℝ) (hc : 0≤c) (t u : unitInterval)
    (h : upperChordLoop c hc t = lowerChordLoop c hc u) :
    upperChordLoop c hc t = horizontal c hc 0 := by
  obtain ⟨s,hs⟩ := upper_chord_loop_proj c hc t
  obtain ⟨v,hv⟩ := lower_chord_loop_proj c hc u
  have he : chordUp c s = chordDown c v := hs.symm.trans ((congrArg (fun z : Curve c => z.val.1) h).trans hv)
  obtain ⟨hs0,_⟩ := chords_intersect_only_at_start c s v s.property.1 v.property.1 he
  have hz : (upperChordLoop c hc t).val.1 = -(c:ℂ) := by
    rw [hs,hs0]
    simp [chordUp]
  apply Subtype.ext
  have hQ := (upperChordLoop c hc t).property
  rw [hz] at hQ
  have hy : (upperChordLoop c hc t).val.2 = 0 := by
    apply pow_eq_zero (n:=2)
    simpa using hQ
  apply Prod.ext
  · rw [hz]; simp [horizontal,hx]
  · rw [hy]; simp [horizontal,hx,horizontalF]

theorem chord_loops_intersection (c : ℝ) (hc : 0≤c) :
    range (upperChordLoop c hc) ∩ range (lowerChordLoop c hc) = {horizontal c hc 0} := by
  ext z
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    exact chord_loop_only_cross c hc t u hu.symm
  · intro h
    rw [mem_singleton_iff] at h
    subst z
    exact ⟨⟨0,(upperChordLoop c hc).source⟩,⟨0,(lowerChordLoop c hc).source⟩⟩

end ThomasYauProjection
end
#print axioms ThomasYauProjection.double_flip_reverse
#print axioms ThomasYauProjection.chord_loop_only_cross
#print axioms ThomasYauProjection.chord_loops_intersection

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set

theorem sqrt_line (w a : ℂ) (t : ℝ) (ht : 0≤t) (h : w^2=(t:ℂ)*a^2) :
    ∃ r : ℝ, w=(r:ℂ)*a := by
  have hf : ((Real.sqrt t : ℝ):ℂ)^2 = (t:ℂ) := by
    exact_mod_cast Real.sq_sqrt ht
  have hh : w^2 = (((Real.sqrt t:ℝ):ℂ)*a)^2 := by rw [mul_pow,hf,h]
  have he : (w-((Real.sqrt t:ℝ):ℂ)*a)*(w+((Real.sqrt t:ℝ):ℂ)*a)=0 := by
    linear_combination hh
  rcases mul_eq_zero.mp he with h₁|h₂
  · exact ⟨Real.sqrt t, sub_eq_zero.mp h₁⟩
  · refine ⟨-Real.sqrt t,?_⟩
    push_cast
    linear_combination h₂

theorem upper_actual_chart_line (c : ℝ) (hc : 0≤c) (U : Set ℂ)
    (H : Over c U ≃ₜ SquareDomain c U)
    (hH : ∀ p, (H p).val^2=p.val.val.1+(c:ℂ))
    (a : ℂ) (ha : a^2=(c:ℂ)+Complex.I)
    (p : Over c U) (hp : p.val∈range (upperChordLoop c hc)) :
    ∃ r : ℝ, (H p).val=(r:ℂ)*a := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨s,hs⟩ := upper_chord_loop_proj c hc t
  apply sqrt_line (H p).val a s s.property.1
  rw [hH,←ht,hs,ha]
  unfold chordUp
  push_cast
  ring

theorem lower_actual_chart_line (c : ℝ) (hc : 0≤c) (U : Set ℂ)
    (H : Over c U ≃ₜ SquareDomain c U)
    (hH : ∀ p, (H p).val^2=p.val.val.1+(c:ℂ))
    (a : ℂ) (ha : a^2=(c:ℂ)-Complex.I)
    (p : Over c U) (hp : p.val∈range (lowerChordLoop c hc)) :
    ∃ r : ℝ, (H p).val=(r:ℂ)*a := by
  obtain ⟨t,ht⟩ := hp
  obtain ⟨s,hs⟩ := lower_chord_loop_proj c hc t
  apply sqrt_line (H p).val a s s.property.1
  rw [hH,←ht,hs,ha]
  unfold chordDown
  push_cast
  ring
end ThomasYauProjection
end
#print axioms ThomasYauProjection.upper_actual_chart_line
#print axioms ThomasYauProjection.lower_actual_chart_line

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set

theorem doublePath_range (c : ℝ) (hc : 0≤c) (p : Path (horizontal c hc 0) (up c hc 1)) :
    range (doublePath c hc p) = range p ∪ range (flipPath c hc p) := by
  rw [doublePath,Path.trans_range,Path.symm_range]

theorem upperChordLoop_range_iff (c : ℝ) (hc : 0≤c) (p : Curve c) :
    p∈range (upperChordLoop c hc) ↔ ∃ t : unitInterval, p.val.1 = chordUp c t := by
  constructor
  · rintro ⟨t,rfl⟩
    exact upper_chord_loop_proj c hc t
  · rintro ⟨t,ht⟩
    let q := liftPath c hc 1 t
    have hx : q.val.1 = p.val.1 := (chord_lift_proj c hc t).trans ht.symm
    have hy : p.val.2^2=q.val.2^2 := by rw [p.property,q.property,hx]
    rw [upperChordLoop,doublePath_range]
    rcases (square_fiber_exact q.val.2 p.val.2).mp hy with h|h
    · left
      refine ⟨t,?_⟩
      apply Subtype.ext
      exact Prod.ext hx h.symm
    · right
      refine ⟨t,?_⟩
      apply Subtype.ext
      exact Prod.ext hx h.symm

theorem conjugate_invol (c : ℝ) (p : Curve c) : conjugate c (conjugate c p)=p := by
  apply Subtype.ext
  simp [conjugate]

theorem lowerChordLoop_range_iff (c : ℝ) (hc : 0≤c) (p : Curve c) :
    p∈range (lowerChordLoop c hc) ↔ ∃ t : unitInterval, p.val.1 = chordDown c t := by
  constructor
  · rintro ⟨t,rfl⟩
    exact lower_chord_loop_proj c hc t
  · rintro ⟨t,ht⟩
    have hx : (conjugate c p).val.1= chordUp c t := by
      change starRingEnd ℂ p.val.1 = _
      rw [ht]
      simp [chordDown,chordUp,sub_eq_add_neg]
    obtain ⟨u,hu⟩ := (upperChordLoop_range_iff c hc _).mpr ⟨t,hx⟩
    refine ⟨u,?_⟩
    change conjugate c (upperChordLoop c hc u) = p
    rw [hu,conjugate_invol]

theorem upper_chart_line_cover (c : ℝ) (hc : 0≤c) (U : Set ℂ)
    (H : Over c U ≃ₜ SquareDomain c U)
    (hH : ∀ p, (H p).val^2=p.val.val.1+(c:ℂ))
    (a : ℂ) (ha : a^2=(c:ℂ)+Complex.I)
    (p : Over c U) (r : ℝ) (hr : r^2≤1)
    (hp : (H p).val=(r:ℂ)*a) : p.val∈range (upperChordLoop c hc) := by
  apply (upperChordLoop_range_iff c hc _).mpr
  refine ⟨⟨r^2,sq_nonneg _,hr⟩,?_⟩
  have hh := hH p
  rw [hp,mul_pow,ha] at hh
  change p.val.val.1=chordUp c (r^2)
  unfold chordUp
  push_cast
  linear_combination -hh

theorem lower_chart_line_cover (c : ℝ) (hc : 0≤c) (U : Set ℂ)
    (H : Over c U ≃ₜ SquareDomain c U)
    (hH : ∀ p, (H p).val^2=p.val.val.1+(c:ℂ))
    (a : ℂ) (ha : a^2=(c:ℂ)-Complex.I)
    (p : Over c U) (r : ℝ) (hr : r^2≤1)
    (hp : (H p).val=(r:ℂ)*a) : p.val∈range (lowerChordLoop c hc) := by
  apply (lowerChordLoop_range_iff c hc _).mpr
  refine ⟨⟨r^2,sq_nonneg _,hr⟩,?_⟩
  have hh := hH p
  rw [hp,mul_pow,ha] at hh
  change p.val.val.1=chordDown c (r^2)
  unfold chordDown
  push_cast
  linear_combination -hh

end ThomasYauProjection
end
#print axioms ThomasYauProjection.upperChordLoop_range_iff
#print axioms ThomasYauProjection.lowerChordLoop_range_iff
#print axioms ThomasYauProjection.upper_chart_line_cover
#print axioms ThomasYauProjection.lower_chart_line_cover

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set

theorem chord_lift_injective (c : ℝ) (hc : 0≤c) :
    Function.Injective (liftPath c hc 1) := by
  intro t u h
  have h' := congrArg (fun p : Curve c => p.val.1) h
  change ((liftPath c hc 1) t).val.1 = ((liftPath c hc 1) u).val.1 at h'
  rw [chord_lift_proj,chord_lift_proj] at h'
  have he := congrArg Complex.im h'
  simp [chordUp,Complex.mul_im] at he
  exact Subtype.ext he

theorem chord_flipped_injective (c : ℝ) (hc : 0≤c) :
    Function.Injective (flipPath c hc (liftPath c hc 1)) := by
  intro t u h
  have h' := congrArg (fun p : Curve c => p.val.1) h
  change ((liftPath c hc 1) t).val.1 = ((liftPath c hc 1) u).val.1 at h'
  rw [chord_lift_proj,chord_lift_proj] at h'
  have he := congrArg Complex.im h'
  simp [chordUp,Complex.mul_im] at he
  exact Subtype.ext he

theorem chord_sheet_meets (c : ℝ) (hc : 0≤c) (t u : unitInterval)
    (h : liftPath c hc 1 t = flipPath c hc (liftPath c hc 1) u) :
    t=u ∧ (t=0 ∨ t=1) := by
  have h' := congrArg (fun p : Curve c => p.val.1) h
  change ((liftPath c hc 1) t).val.1 = ((liftPath c hc 1) u).val.1 at h'
  rw [chord_lift_proj,chord_lift_proj] at h'
  have he := congrArg Complex.im h'
  simp [chordUp,Complex.mul_im] at he
  have htu : t=u := Subtype.ext he
  subst u
  have hy := congrArg (fun p : Curve c => p.val.2) h
  change ((liftPath c hc 1) t).val.2 = -((liftPath c hc 1) t).val.2 at hy
  have hz : ((liftPath c hc 1) t).val.2 = 0 := by linear_combination hy / 2
  have hQ := (liftPath c hc 1 t).property
  rw [hz,chord_lift_proj] at hQ
  have hq : Q c (chordUp c t) = 0 := by simpa [Q] using hQ.symm
  refine ⟨rfl,?_⟩
  by_contra hn
  push_neg at hn
  have ht : (t:ℝ)∈Ioo 0 1 :=
    ⟨lt_of_le_of_ne t.property.1 fun h => hn.1 (Subtype.ext h.symm),
      lt_of_le_of_ne t.property.2 fun h => hn.2 (Subtype.ext h)⟩
  obtain ⟨h₁,h₂,h₃⟩ := upper_chord_no_branch_interior c t ht
  rcases (Q_zero_iff c _).mp hq with h|h|h <;> contradiction

theorem actual_two_embedded_arcs (c : ℝ) (hc : 0≤c) :
    Topology.IsEmbedding (liftPath c hc 1) ∧
    Topology.IsEmbedding (flipPath c hc (liftPath c hc 1)) := by
  constructor
  · exact ((liftPath c hc 1).continuous.isClosedEmbedding (chord_lift_injective c hc)).isEmbedding
  · exact ((flipPath c hc (liftPath c hc 1)).continuous.isClosedEmbedding (chord_flipped_injective c hc)).isEmbedding

end ThomasYauProjection
end
#print axioms ThomasYauProjection.chord_sheet_meets
#print axioms ThomasYauProjection.actual_two_embedded_arcs

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set

theorem chord_double_inj_Ico (c : ℝ) (hc : 0≤c) (t u : unitInterval)
    (ht : (t:ℝ)<1) (hu : (u:ℝ)<1)
    (h : upperChordLoop c hc t = upperChordLoop c hc u) : t=u := by
  unfold upperChordLoop doublePath at h
  rw [Path.trans_apply,Path.trans_apply] at h
  split_ifs at h with h₁ h₂ h₂
  · have he := chord_lift_injective c hc h
    apply Subtype.ext
    have he' := congrArg (fun v : unitInterval => (v:ℝ)) he
    simp at he'
    linarith
  · rw [Path.symm_apply] at h
    obtain ⟨he,hend⟩ := chord_sheet_meets c hc _ _ h
    have he' := congrArg (fun v : unitInterval => (v:ℝ)) he
    simp [unitInterval.coe_symm_eq] at he'
    rcases hend with he0|he1
    · have hh := congrArg (fun v : unitInterval => (v:ℝ)) he0
      simp at hh
      exfalso
      have hh' : (t:ℝ)=0 := congrArg (fun v : unitInterval => (v:ℝ)) hh
      linarith
    · have hh := congrArg (fun v : unitInterval => (v:ℝ)) he1
      simp at hh
      exfalso
      linarith
  · rw [Path.symm_apply] at h
    obtain ⟨he,hend⟩ := chord_sheet_meets c hc _ _ h.symm
    have he' := congrArg (fun v : unitInterval => (v:ℝ)) he
    simp [unitInterval.coe_symm_eq] at he'
    rcases hend with he0|he1
    · have hh := congrArg (fun v : unitInterval => (v:ℝ)) he0
      simp at hh
      exfalso
      have hh' : (u:ℝ)=0 := congrArg (fun v : unitInterval => (v:ℝ)) hh
      linarith
    · have hh := congrArg (fun v : unitInterval => (v:ℝ)) he1
      simp at hh
      exfalso
      linarith
  · rw [Path.symm_apply,Path.symm_apply] at h
    have he := chord_flipped_injective c hc h
    apply Subtype.ext
    have he' := congrArg (fun v : unitInterval => (v:ℝ)) he
    simp [unitInterval.coe_symm_eq] at he'
    linarith

def circleUpper (c : ℝ) (hc : 0≤c) : AddCircle (1:ℝ) → Curve c :=
  AddCircle.liftIco 1 0 (upperChordLoop c hc).extend

theorem continuous_circleUpper (c : ℝ) (hc : 0≤c) : Continuous (circleUpper c hc) := by
  apply AddCircle.liftIco_zero_continuous
  · simp
  · exact (upperChordLoop c hc).continuous_extend.continuousOn

theorem circleUpper_injective (c : ℝ) (hc : 0≤c) : Function.Injective (circleUpper c hc) := by
  intro t u h
  obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico t
  obtain ⟨y,hy,rfl⟩ := AddCircle.eq_coe_Ico u
  unfold circleUpper at h
  rw [AddCircle.liftIco_zero_coe_apply hx,AddCircle.liftIco_zero_coe_apply hy] at h
  rw [(upperChordLoop c hc).extend_extends ⟨hx.1,hx.2.le⟩,
      (upperChordLoop c hc).extend_extends ⟨hy.1,hy.2.le⟩] at h
  have he := chord_double_inj_Ico c hc ⟨x,hx.1,hx.2.le⟩ ⟨y,hy.1,hy.2.le⟩ hx.2 hy.2 h
  exact congrArg (fun v : unitInterval => ((v:ℝ):AddCircle (1:ℝ))) he

theorem actual_circle_embedding (c : ℝ) (hc : 0≤c) : Topology.IsEmbedding (circleUpper c hc) :=
  ((continuous_circleUpper c hc).isClosedEmbedding (circleUpper_injective c hc)).isEmbedding

end ThomasYauProjection
end
#print axioms ThomasYauProjection.chord_double_inj_Ico
#print axioms ThomasYauProjection.actual_circle_embedding

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set

theorem circleUpper_on_interval (c : ℝ) (hc : 0≤c) (t : unitInterval) :
    circleUpper c hc ((t:ℝ):AddCircle (1:ℝ)) = upperChordLoop c hc t := by
  by_cases ht : (t:ℝ)<1
  · unfold circleUpper
    rw [AddCircle.liftIco_zero_coe_apply ⟨t.property.1,ht⟩]
    exact (upperChordLoop c hc).extend_extends' t
  · have h : t=1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    subst t
    change circleUpper c hc ((1:ℝ):AddCircle (1:ℝ)) = upperChordLoop c hc 1
    have hz : ((1:ℝ):AddCircle (1:ℝ)) = 0 := AddCircle.coe_period _
    rw [hz]
    change circleUpper c hc ((0:ℝ):AddCircle (1:ℝ)) = _
    unfold circleUpper
    rw [AddCircle.liftIco_zero_coe_apply (by norm_num : (0:ℝ)∈Ico 0 1)]
    simp

theorem circleUpper_range (c : ℝ) (hc : 0≤c) :
    range (circleUpper c hc) = range (upperChordLoop c hc) := by
  ext p
  constructor
  · rintro ⟨t,rfl⟩
    obtain ⟨x,hx,rfl⟩ := AddCircle.eq_coe_Ico t
    exact ⟨⟨x,hx.1,hx.2.le⟩,(circleUpper_on_interval c hc ⟨x,hx.1,hx.2.le⟩).symm⟩
  · rintro ⟨t,rfl⟩
    exact ⟨((t:ℝ):AddCircle (1:ℝ)),circleUpper_on_interval c hc t⟩

def circleLower (c : ℝ) (hc : 0≤c) : AddCircle (1:ℝ) → Curve c :=
  conjugate c ∘ circleUpper c hc

theorem continuous_circleLower (c : ℝ) (hc : 0≤c) : Continuous (circleLower c hc) :=
  (continuous_conjugate c).comp (continuous_circleUpper c hc)

theorem circleLower_injective (c : ℝ) (hc : 0≤c) : Function.Injective (circleLower c hc) := by
  intro t u h
  have he := congrArg (conjugate c) h
  change conjugate c (conjugate c (circleUpper c hc t)) =
    conjugate c (conjugate c (circleUpper c hc u)) at he
  rw [conjugate_invol,conjugate_invol] at he
  exact circleUpper_injective c hc he

theorem actual_lower_circle_embedding (c : ℝ) (hc : 0≤c) : Topology.IsEmbedding (circleLower c hc) :=
  ((continuous_circleLower c hc).isClosedEmbedding (circleLower_injective c hc)).isEmbedding

end ThomasYauProjection
end
#print axioms ThomasYauProjection.circleUpper_range
#print axioms ThomasYauProjection.actual_lower_circle_embedding

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths

def clamp (a b x : ℝ) := max a (min b x)
def Box (c : ℝ) : Set ℂ := {x | -c ≤ x.re ∧ x.re≤0 ∧ -1≤x.im ∧ x.im≤1}
def clampBox (c : ℝ) (x : ℂ) : ℂ :=
  (clamp (-c) 0 x.re : ℂ) + (clamp (-1) 1 x.im : ℂ)*Complex.I

theorem clamp_bounds (a b x : ℝ) (hab : a≤b) : a≤clamp a b x ∧ clamp a b x≤b := by
  exact ⟨le_max_left _ _,max_le hab (min_le_left _ _)⟩

theorem clamp_fixed {a b x : ℝ} (hx : a≤x ∧ x≤b) : clamp a b x=x := by
  rw [clamp,min_eq_right hx.2,max_eq_right hx.1]

theorem clampBox_cont (c : ℝ) : Continuous (clampBox c) := by
  unfold clampBox clamp
  fun_prop

theorem clampBox_mem (c : ℝ) (hc : 0≤c) (x : ℂ) : clampBox c x ∈ Box c := by
  have hr := clamp_bounds (-c) 0 x.re (by linarith)
  have hi := clamp_bounds (-1) 1 x.im (by norm_num)
  change -c ≤ (clampBox c x).re ∧ (clampBox c x).re≤0 ∧ -1≤(clampBox c x).im ∧ (clampBox c x).im≤1
  simpa [clampBox,Complex.mul_re,Complex.mul_im] using And.intro hr.1 (And.intro hr.2 hi)

theorem clampBox_fixed (c : ℝ) (x : ℂ) (hx : x ∈ Box c) : clampBox c x=x := by
  apply Complex.ext <;> simp [clampBox,Complex.mul_re,Complex.mul_im,clamp_fixed ⟨hx.1,hx.2.1⟩,clamp_fixed hx.2.2]

theorem clamp_signed (a b z x : ℝ) (hz : a≤z ∧ z≤b) :
    0≤(clamp a b x-z)*(x-z) ∧ |clamp a b x-z|≤|x-z| := by
  by_cases h : x≤a
  · have hmin : min b x=x := min_eq_right (le_trans h (le_trans hz.1 hz.2))
    rw [clamp,hmin,max_eq_left h]
    have h1 : a-z≤0 := sub_nonpos.mpr hz.1
    have h2 : x-z≤0 := sub_nonpos.mpr (le_trans h hz.1)
    rw [abs_of_nonpos h1,abs_of_nonpos h2]
    constructor
    · exact mul_nonneg_of_nonpos_of_nonpos h1 h2
    · linarith
  · by_cases h' : b≤x
    · rw [clamp,min_eq_left h',max_eq_right (le_trans hz.1 hz.2)]
      have h1 : 0≤b-z := sub_nonneg.mpr hz.2
      have h2 : 0≤x-z := sub_nonneg.mpr (le_trans hz.2 h')
      rw [abs_of_nonneg h1,abs_of_nonneg h2]
      exact ⟨mul_nonneg h1 h2,by linarith⟩
    · rw [clamp_fixed ⟨le_of_lt (lt_of_not_ge h),le_of_lt (lt_of_not_ge h')⟩]
      exact ⟨by nlinarith [sq_nonneg (x-z)],le_rfl⟩

theorem clampBox_relative (c : ℝ) (x z : ℂ) (hz : z∈Box c) :
    0≤((clampBox c x-z)*starRingEnd ℂ (x-z)).re ∧
      Complex.normSq (clampBox c x-z) ≤ Complex.normSq (x-z) := by
  obtain ⟨hr,har⟩ := clamp_signed (-c) 0 z.re x.re ⟨hz.1,hz.2.1⟩
  obtain ⟨hi,hai⟩ := clamp_signed (-1) 1 z.im x.im hz.2.2
  have hr2 : (clamp (-c) 0 x.re-z.re)^2≤(x.re-z.re)^2 := (sq_le_sq).mpr har
  have hi2 : (clamp (-1) 1 x.im-z.im)^2≤(x.im-z.im)^2 := (sq_le_sq).mpr hai
  constructor
  · simp [clampBox,Complex.mul_re,Complex.mul_im]
    nlinarith [hr,hi]
  · simp [Complex.normSq_apply,clampBox,Complex.mul_re,Complex.mul_im]
    nlinarith

def boxHom (c t : ℝ) (x : ℂ) : ℂ := ((1-t:ℝ):ℂ)*x+(t:ℂ)*clampBox c x

theorem boxHom_no_branch_before_end (c t : ℝ) (x z : ℂ) (hz : z∈Box c)
    (ht : 0≤t) (ht' : t<1) (hx : x≠z) : boxHom c t x ≠ z := by
  intro he
  have hh : ((1-t:ℝ):ℂ)*(x-z)+(t:ℂ)*(clampBox c x-z)=0 := by
    unfold boxHom at he
    push_cast at *
    linear_combination he
  have hreal := congrArg (fun w:ℂ => (w*starRingEnd ℂ (x-z)).re) hh
  have hd := (clampBox_relative c x z hz).1
  have hn : 0<Complex.normSq (x-z) := Complex.normSq_pos.mpr (sub_ne_zero.mpr hx)
  have hnorm : ((x-z)*starRingEnd ℂ (x-z)).re = Complex.normSq (x-z) := by
    simp [Complex.mul_re,Complex.normSq_apply]
    ring
  have hsum : (1-t)*Complex.normSq (x-z)+t*((clampBox c x-z)*starRingEnd ℂ (x-z)).re=0 := by
    simp only [add_mul,mul_assoc,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,zero_add] at hreal
    rw [←hnorm]
    simp only [Complex.mul_re]
    simpa using hreal
  nlinarith [mul_pos (sub_pos.mpr ht') hn,mul_nonneg ht hd]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.clampBox_relative
#print axioms ThomasYauProjection.boxHom_no_branch_before_end

noncomputable section
namespace ThomasYauProjection
open Set

theorem branchPoints_in_box (c : ℝ) (hc : 0≤c) :
    -(c:ℂ)∈Box c ∧ Complex.I∈Box c ∧ -Complex.I∈Box c := by
  simp [Box,hc]

theorem boxHom_cont (c : ℝ) : Continuous (fun p : unitInterval × ℂ => boxHom c p.1 p.2) := by
  unfold boxHom
  unfold clampBox clamp
  fun_prop

theorem boxHom_fixed (c : ℝ) (x : ℂ) (hx : x∈Box c) (t : ℝ) : boxHom c t x=x := by
  unfold boxHom
  rw [clampBox_fixed c x hx]
  push_cast
  ring

theorem boxHom_origin (c : ℝ) (x : ℂ) : boxHom c 0 x=x := by simp [boxHom]
theorem boxHom_terminal (c : ℝ) (x : ℂ) : boxHom c 1 x=clampBox c x := by simp [boxHom]

theorem boxHom_preserve_nonbranch (c t : ℝ) (hc : 0≤c) (x : ℂ) (hx : Q c x≠0)
    (ht : 0≤t) (ht' : t<1) : Q c (boxHom c t x)≠0 := by
  obtain ⟨h₁,h₂,h₃⟩ := branchPoints_in_box c hc
  intro h
  rcases (Q_zero_iff c _).mp h with h|h|h
  · exact boxHom_no_branch_before_end c t x _ h₁ ht ht' (fun h => hx ((Q_zero_iff c _).mpr (Or.inl h))) h
  · exact boxHom_no_branch_before_end c t x _ h₂ ht ht' (fun h => hx ((Q_zero_iff c _).mpr (Or.inr (Or.inl h)))) h
  · exact boxHom_no_branch_before_end c t x _ h₃ ht ht' (fun h => hx ((Q_zero_iff c _).mpr (Or.inr (Or.inr h)))) h

end ThomasYauProjection
end
#print axioms ThomasYauProjection.boxHom_cont
#print axioms ThomasYauProjection.boxHom_preserve_nonbranch

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths

def relRatio (c t : ℝ) (x a : ℂ) : ℂ :=
  if x=a then 1 else ((1-t:ℝ):ℂ)+(t:ℂ)*((clampBox c x-a)/(x-a))

theorem relRatio_mul (c t : ℝ) (x a : ℂ) (ha : a∈Box c) :
    relRatio c t x a*(x-a)=boxHom c t x-a := by
  unfold relRatio
  split_ifs with h
  · subst x
    rw [boxHom_fixed c a ha]
    simp
  · have hn : x-a≠0 := sub_ne_zero.mpr h
    unfold boxHom
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn]
    push_cast
    ring

theorem clampRatio_re (c : ℝ) (x a : ℂ) (ha : a∈Box c) :
    0≤((clampBox c x-a)/(x-a)).re := by
  have h := (clampBox_relative c x a ha).1
  rw [div_eq_mul_inv,Complex.inv_def,←mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg h (inv_nonneg.mpr (Complex.normSq_nonneg _))

theorem clampRatio_norm (c : ℝ) (x a : ℂ) (ha : a∈Box c) :
    ‖(clampBox c x-a)/(x-a)‖≤1 := by
  by_cases h : x=a
  · simp [h]
  have hn := Complex.normSq_pos.mpr (sub_ne_zero.mpr h)
  have hnorm : Complex.normSq ((clampBox c x-a)/(x-a))≤1 := by
    rw [Complex.normSq_div,div_le_iff₀ hn,one_mul]
    exact (clampBox_relative c x a ha).2
  rw [←Complex.sq_norm] at hnorm
  nlinarith [norm_nonneg ((clampBox c x-a)/(x-a))]

theorem relRatio_re (c t : ℝ) (x a : ℂ) (ha : a∈Box c) (ht : t∈Icc (0:ℝ) 1) :
    0≤(relRatio c t x a).re := by
  unfold relRatio
  split_ifs
  · simp
  · simp [Complex.mul_re]
    exact add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (clampRatio_re c x a ha))

theorem relRatio_norm (c t : ℝ) (x a : ℂ) (ha : a∈Box c) (ht : t∈Icc (0:ℝ) 1) :
    ‖relRatio c t x a‖≤1 := by
  unfold relRatio
  split_ifs
  · simp
  · calc
      _ ≤ ‖((1-t:ℝ):ℂ)‖+‖(t:ℂ)*((clampBox c x-a)/(x-a))‖ := norm_add_le _ _
      _ = (1-t)+t*‖(clampBox c x-a)/(x-a)‖ := by
        rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
           abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      _ ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left (clampRatio_norm c x a ha) ht.1]

theorem root_norm_le_one (z : ℂ) (hz : ‖z‖≤1) : ‖root z‖≤1 := by
  have h := congrArg norm (root_sq z)
  rw [norm_pow] at h
  nlinarith [norm_nonneg (root z)]

def boxMultiplier (c t : ℝ) (x : ℂ) : ℂ :=
  root (relRatio c t x (-(c:ℂ)))*root (relRatio c t x Complex.I)*root (relRatio c t x (-Complex.I))

theorem boxMultiplier_norm (c t : ℝ) (hc : 0≤c) (x : ℂ) (ht : t∈Icc (0:ℝ) 1) :
    ‖boxMultiplier c t x‖≤1 := by
  obtain ⟨h₁,h₂,h₃⟩ := branchPoints_in_box c hc
  unfold boxMultiplier
  rw [norm_mul,norm_mul]
  have h1 := root_norm_le_one _ (relRatio_norm c t x _ h₁ ht)
  have h2 := root_norm_le_one _ (relRatio_norm c t x _ h₂ ht)
  have h3 := root_norm_le_one _ (relRatio_norm c t x _ h₃ ht)
  exact mul_le_one₀ (mul_le_one₀ h1 (norm_nonneg _) h2) (norm_nonneg _) h3

theorem boxLift_sq (c t : ℝ) (hc : 0≤c) (p : Curve c) :
    (p.val.2*boxMultiplier c t p.val.1)^2=Q c (boxHom c t p.val.1) := by
  obtain ⟨h₁,h₂,h₃⟩ := branchPoints_in_box c hc
  unfold boxMultiplier
  rw [mul_pow,mul_pow,mul_pow,root_sq,root_sq,root_sq,p.property]
  change Q c p.val.1 * (relRatio c t p.val.1 (-(c:ℂ))*relRatio c t p.val.1 Complex.I*relRatio c t p.val.1 (-Complex.I)) = _
  rw [Q_factor,Q_factor]
  have h1 := relRatio_mul c t p.val.1 _ h₁
  have h2 := relRatio_mul c t p.val.1 _ h₂
  have h3 := relRatio_mul c t p.val.1 _ h₃
  rw [sub_neg_eq_add,sub_neg_eq_add] at h1 h3
  rw [←h1,←h2,←h3]
  ring

def boxLift (c : ℝ) (hc : 0≤c) (pt : unitInterval × Curve c) : Curve c :=
  ⟨(boxHom c pt.1 pt.2.val.1,pt.2.val.2*boxMultiplier c pt.1 pt.2.val.1),boxLift_sq c pt.1 hc pt.2⟩

theorem relRatio_one_fixed (c t : ℝ) (x a : ℂ) (hx : x∈Box c) : relRatio c t x a=1 := by
  unfold relRatio
  split_ifs with h
  · rfl
  · rw [clampBox_fixed c x hx,div_self (sub_ne_zero.mpr h)]
    push_cast
    ring

theorem boxLift_fixed (c : ℝ) (hc : 0≤c) (p : Curve c) (hp : p.val.1∈Box c) (t : unitInterval) :
    boxLift c hc (t,p)=p := by
  apply Subtype.ext
  apply Prod.ext
  · exact boxHom_fixed c p.val.1 hp t
  · simp [boxLift,boxMultiplier,relRatio_one_fixed c _ _ _ hp,root]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.boxLift_sq
#print axioms ThomasYauProjection.boxMultiplier_norm
#print axioms ThomasYauProjection.boxLift_fixed

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths Filter

theorem relRatio_cont_off (c : ℝ) (a : ℂ) (pt : unitInterval×Curve c) (h : pt.2.val.1≠a) :
    ContinuousAt (fun q : unitInterval×Curve c => relRatio c q.1 q.2.val.1 a) pt := by
  have hx : Continuous (fun q : unitInterval×Curve c => q.2.val.1) := by fun_prop
  have ht : Continuous (fun q : unitInterval×Curve c => ((q.1:ℝ):ℂ)) := by fun_prop
  have hcl : Continuous (fun q : unitInterval×Curve c => clampBox c q.2.val.1) := (clampBox_cont c).comp hx
  have hf : ContinuousAt (fun q : unitInterval×Curve c => (1-((q.1:ℝ):ℂ))+
        ((q.1:ℝ):ℂ)*((clampBox c q.2.val.1-a)/(q.2.val.1-a))) pt :=
    (continuous_const.sub ht).continuousAt.add (ht.continuousAt.mul
      ((hcl.sub continuous_const).continuousAt.div (hx.sub continuous_const).continuousAt (sub_ne_zero.mpr h)))
  have he : ∀ᶠ q in 𝓝 pt, q.2.val.1≠a := hx.continuousAt.eventually_ne h
  apply hf.congr
  filter_upwards [he] with q hq
  simp [relRatio,hq]

theorem boxLift_cont (c : ℝ) (hc : 0≤c) : Continuous (boxLift c hc) := by
  apply Continuous.subtype_mk
  have hx : Continuous (fun q : unitInterval×Curve c => boxHom c q.1 q.2.val.1) :=
    (boxHom_cont c).comp (continuous_fst.prodMk (continuous_fst.comp (continuous_subtype_val.comp continuous_snd)))
  refine hx.prodMk ?_
  apply continuous_iff_continuousAt.mpr
  intro pt
  have hy : Continuous (fun q : unitInterval×Curve c => q.2.val.2) := by fun_prop
  by_cases h : Q c pt.2.val.1=0
  · have hz : pt.2.val.2=0 := pow_eq_zero (pt.2.property.trans h)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp hy.continuousAt ε hε
    refine ⟨δ,hδ,?_⟩
    intro q hq
    have he := hbound hq
    rw [hz,dist_zero_right] at he
    simp only [hz,zero_mul,dist_zero_right,norm_mul]
    exact lt_of_le_of_lt (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (boxMultiplier_norm c q.1 hc q.2.val.1 q.1.property) (norm_nonneg q.2.val.2)) he
  · obtain ⟨h₁,h₂,h₃⟩ := branchPoints_in_box c hc
    have hn₁ : pt.2.val.1≠-(c:ℂ) := fun he => h ((Q_zero_iff c _).mpr (Or.inl he))
    have hn₂ : pt.2.val.1≠Complex.I := fun he => h ((Q_zero_iff c _).mpr (Or.inr (Or.inl he)))
    have hn₃ : pt.2.val.1≠ -Complex.I := fun he => h ((Q_zero_iff c _).mpr (Or.inr (Or.inr he)))
    have h₁' := ContinuousAt.comp' (f := fun q : unitInterval×Curve c => relRatio c q.1 q.2.val.1 (-(c:ℂ))) (g := root) (root_cont_at (Or.inl (relRatio_re c pt.1 pt.2.val.1 _ h₁ pt.1.property)))
      (relRatio_cont_off c _ pt hn₁)
    have h₂' := ContinuousAt.comp' (f := fun q : unitInterval×Curve c => relRatio c q.1 q.2.val.1 Complex.I) (g := root) (root_cont_at (Or.inl (relRatio_re c pt.1 pt.2.val.1 _ h₂ pt.1.property)))
      (relRatio_cont_off c _ pt hn₂)
    have h₃' := ContinuousAt.comp' (f := fun q : unitInterval×Curve c => relRatio c q.1 q.2.val.1 (-Complex.I)) (g := root) (root_cont_at (Or.inl (relRatio_re c pt.1 pt.2.val.1 _ h₃ pt.1.property)))
      (relRatio_cont_off c _ pt hn₃)
    exact hy.continuousAt.mul ((h₁'.mul h₂').mul h₃')

theorem relRatio_origin (c : ℝ) (x a : ℂ) : relRatio c 0 x a=1 := by
  simp [relRatio]

theorem boxLift_origin (c : ℝ) (hc : 0≤c) (p : Curve c) : boxLift c hc (0,p)=p := by
  apply Subtype.ext
  simp [boxLift,boxHom_origin,boxMultiplier,relRatio_origin,root]

theorem boxLift_terminal (c : ℝ) (hc : 0≤c) (p : Curve c) : (boxLift c hc (1,p)).val.1∈Box c := by
  change boxHom c 1 p.val.1∈Box c
  rw [boxHom_terminal]
  exact clampBox_mem c hc _

end ThomasYauProjection
end
#print axioms ThomasYauProjection.boxLift_cont
#print axioms ThomasYauProjection.boxLift_origin
#print axioms ThomasYauProjection.boxLift_terminal

noncomputable section
namespace ThomasYauProjection
open ThomasYauClosedPaths Set

def boxRetract (c : ℝ) (hc : 0≤c) : C(Curve c, Over c (Box c)) where
  toFun p := ⟨boxLift c hc (1,p),boxLift_terminal c hc p⟩
  continuous_toFun := ((boxLift_cont c hc).comp (continuous_const.prodMk continuous_id)).subtype_mk _

def boxIncl (c : ℝ) : C(Over c (Box c), Curve c) := ⟨Subtype.val,continuous_subtype_val⟩

theorem boxRetract_left_inv (c : ℝ) (hc : 0≤c) (p : Over c (Box c)) :
   boxRetract c hc (boxIncl c p) = p := by
  apply Subtype.ext
  exact boxLift_fixed c hc p.val p.property 1

def actual_box_strong_homotopy (c : ℝ) (hc : 0≤c) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Curve c)) ((boxIncl c).comp (boxRetract c hc))
      {p : Curve c | p.val.1∈Box c} where
  toFun := boxLift c hc
  continuous_toFun := boxLift_cont c hc
  map_zero_left := boxLift_origin c hc
  map_one_left := fun _ => rfl
  prop' t p hp := boxLift_fixed c hc p hp t

end ThomasYauProjection
end
#print axioms ThomasYauProjection.actual_box_strong_homotopy
#print axioms ThomasYauProjection.boxRetract_left_inv

noncomputable section
namespace ThomasYauProjection
open Set

def Tree (c : ℝ) : Set ℂ := {z | z∈Box c ∧ (z.re=0 ∨ z.im=0)}
def shrinkD (z : ℂ) : ℝ := min (-z.re) |z.im|
def treeBase (z : ℂ) : ℂ :=
  ((z.re+shrinkD z:ℝ):ℂ) +
  ((max (z.im-shrinkD z) 0 + min (z.im+shrinkD z) 0:ℝ):ℂ)*Complex.I

theorem shrinkD_bounds (c : ℝ) (z : ℂ) (hz : z∈Box c) :
    0≤shrinkD z ∧ shrinkD z≤ -z.re ∧ shrinkD z≤|z.im| := by
  exact ⟨le_min (by linarith [hz.2.1]) (abs_nonneg _),min_le_left _ _,min_le_right _ _⟩

theorem treeBase_re (z : ℂ) : (treeBase z).re=z.re+shrinkD z := by
  simp [treeBase,Complex.mul_re]

theorem treeBase_im_pos (c : ℝ) (z : ℂ) (hz : z∈Box c) (hp : 0≤z.im) :
    (treeBase z).im=z.im-shrinkD z := by
  obtain ⟨h0,_,hd⟩ := shrinkD_bounds c z hz
  rw [abs_of_nonneg hp] at hd
  simp [treeBase,Complex.mul_im,max_eq_left (sub_nonneg.mpr hd),min_eq_right (add_nonneg hp h0)]

theorem treeBase_im_neg (c : ℝ) (z : ℂ) (hz : z∈Box c) (hp : z.im≤0) :
    (treeBase z).im=z.im+shrinkD z := by
  obtain ⟨h0,_,hd⟩ := shrinkD_bounds c z hz
  rw [abs_of_nonpos hp] at hd
  simp [treeBase,Complex.mul_im,max_eq_right (by linarith : z.im-shrinkD z≤0),min_eq_left (by linarith : z.im+shrinkD z≤0)]

theorem treeBase_cont : Continuous treeBase := by unfold treeBase shrinkD; fun_prop

theorem treeBase_mem (c : ℝ) (z : ℂ) (hz : z∈Box c) : treeBase z∈Tree c := by
  obtain ⟨h0,hx,hy⟩ := shrinkD_bounds c z hz
  refine ⟨?_,?_⟩
  · change -c≤(treeBase z).re ∧ (treeBase z).re≤0 ∧ -1≤(treeBase z).im ∧ (treeBase z).im≤1
    rw [treeBase_re]
    refine ⟨by linarith [hz.1],by linarith,?_⟩
    by_cases hp : 0≤z.im
    · rw [treeBase_im_pos c z hz hp]
      rw [abs_of_nonneg hp] at hy
      exact ⟨by linarith,by linarith [hz.2.2.2]⟩
    · have hn := le_of_not_ge hp
      rw [treeBase_im_neg c z hz hn]
      rw [abs_of_nonpos hn] at hy
      exact ⟨by linarith [hz.2.2.1],by linarith⟩
  · by_cases hd : -z.re≤|z.im|
    · left
      rw [treeBase_re,shrinkD,min_eq_left hd]
      ring
    · right
      have he : shrinkD z=|z.im| := min_eq_right (le_of_lt (lt_of_not_ge hd))
      by_cases hp : 0≤z.im
      · rw [treeBase_im_pos c z hz hp,he,abs_of_nonneg hp,sub_self]
      · have hn := le_of_not_ge hp
        rw [treeBase_im_neg c z hz hn,he,abs_of_nonpos hn,add_neg_cancel]

theorem treeBase_fixed (c : ℝ) (z : ℂ) (hz : z∈Tree c) : treeBase z=z := by
  have hd : shrinkD z=0 := by
    rcases hz.2 with hr|hi
    · rw [shrinkD,hr,neg_zero,min_eq_left (abs_nonneg _)]
    · rw [shrinkD,hi,abs_zero,min_eq_right (by linarith [hz.1.2.1])]
  apply Complex.ext
  · rw [treeBase_re,hd,add_zero]
  · by_cases hp : 0≤z.im
    · rw [treeBase_im_pos c z hz.1 hp,hd,sub_zero]
    · rw [treeBase_im_neg c z hz.1 (le_of_not_ge hp),hd,add_zero]

theorem tree_branches (c : ℝ) (hc : 0≤c) :
    -(c:ℂ)∈Tree c ∧ Complex.I∈Tree c ∧ -Complex.I∈Tree c := by
  simp [Tree,Box,hc]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.treeBase_mem
#print axioms ThomasYauProjection.treeBase_fixed
#print axioms ThomasYauProjection.treeBase_cont

noncomputable section
namespace ThomasYauProjection
open Set

def Branch (c : ℝ) (a : ℂ) : Prop := a=-(c:ℂ) ∨ a=Complex.I ∨ a= -Complex.I

theorem tree_relative_dot (c : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) :
    0≤((treeBase x-a)*starRingEnd ℂ (x-a)).re := by
  have hr := (treeBase_mem c x hx).1
  obtain ⟨hd,hdx,hdy⟩ := shrinkD_bounds c x hx
  rcases ha with h|h|h
  · subst a
    have h₁ : 0≤(treeBase x).re+c := by linarith [hr.1]
    have h₂ : 0≤x.re+c := by linarith [hx.1]
    have him : 0≤(treeBase x).im*x.im := by
      by_cases hp : 0≤x.im
      · rw [treeBase_im_pos c x hx hp]
        rw [abs_of_nonneg hp] at hdy
        exact mul_nonneg (sub_nonneg.mpr hdy) hp
      · have hn := le_of_not_ge hp
        rw [treeBase_im_neg c x hx hn]
        rw [abs_of_nonpos hn] at hdy
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) hn
    simp [Complex.mul_re]
    nlinarith [mul_nonneg h₁ h₂,him]
  · subst a
    have h₁ : 0≤(treeBase x).re*x.re := mul_nonneg_of_nonpos_of_nonpos hr.2.1 hx.2.1
    have h₂ : 0≤((treeBase x).im-1)*(x.im-1) :=
      mul_nonneg_of_nonpos_of_nonpos (by linarith [hr.2.2.2]) (by linarith [hx.2.2.2])
    simp [Complex.mul_re]
    nlinarith
  · subst a
    have h₁ : 0≤(treeBase x).re*x.re := mul_nonneg_of_nonpos_of_nonpos hr.2.1 hx.2.1
    have h₂ : 0≤((treeBase x).im+1)*(x.im+1) :=
      mul_nonneg (by linarith [hr.2.2.1]) (by linarith [hx.2.2.1])
    simp [Complex.mul_re]
    nlinarith

theorem shrinkD_le_branch_norm (c : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) :
    shrinkD x≤‖x-a‖ := by
  obtain ⟨_,hdx,hdy⟩ := shrinkD_bounds c x hx
  rcases ha with h|h|h
  · subst a
    exact hdy.trans (by simpa using Complex.abs_im_le_norm (x-(-(c:ℂ))))
  · subst a
    exact hdx.trans (by simpa [abs_of_nonpos hx.2.1] using Complex.abs_re_le_norm (x-Complex.I))
  · subst a
    exact hdx.trans (by simpa [abs_of_nonpos hx.2.1] using Complex.abs_re_le_norm (x-(-Complex.I)))

theorem tree_displacement (c : ℝ) (x : ℂ) (hx : x∈Box c) :
    ‖treeBase x-x‖≤2*shrinkD x := by
  have h0 := (shrinkD_bounds c x hx).1
  have hs : ‖treeBase x-x‖^2=2*(shrinkD x)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.sub_re,Complex.sub_im,treeBase_re]
    by_cases hp : 0≤x.im
    · rw [treeBase_im_pos c x hx hp]; ring
    · rw [treeBase_im_neg c x hx (le_of_not_ge hp)]; ring
  nlinarith [norm_nonneg (treeBase x-x),sq_nonneg (‖treeBase x-x‖-2*shrinkD x)]

theorem tree_relative_norm (c : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) :
    ‖treeBase x-a‖≤3*‖x-a‖ := by
  calc
    ‖treeBase x-a‖=‖(treeBase x-x)+(x-a)‖ := by congr 1; ring
    _ ≤ ‖treeBase x-x‖+‖x-a‖ := norm_add_le _ _
    _ ≤ 3*‖x-a‖ := by linarith [tree_displacement c x hx,shrinkD_le_branch_norm c x a hx ha]

theorem tree_branch_fixed (c : ℝ) (hc : 0≤c) (a : ℂ) (ha : Branch c a) : treeBase a=a := by
  obtain ⟨h₁,h₂,h₃⟩ := tree_branches c hc
  rcases ha with h|h|h <;> subst a
  · exact treeBase_fixed c _ h₁
  · exact treeBase_fixed c _ h₂
  · exact treeBase_fixed c _ h₃

end ThomasYauProjection
end
#print axioms ThomasYauProjection.tree_relative_dot
#print axioms ThomasYauProjection.tree_relative_norm

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths

def treeHom (t : ℝ) (x : ℂ) := ((1-t:ℝ):ℂ)*x+(t:ℂ)*treeBase x
def treeRatio (t : ℝ) (x a : ℂ) : ℂ :=
  if x=a then 1 else ((1-t:ℝ):ℂ)+(t:ℂ)*((treeBase x-a)/(x-a))

theorem treeHom_fixed (c : ℝ) (t : ℝ) (x : ℂ) (hx : x∈Tree c) :
    treeHom t x=x := by
  unfold treeHom
  rw [treeBase_fixed c x hx]
  push_cast
  ring

theorem treeRatio_mul (c t : ℝ) (hc : 0≤c) (x a : ℂ) (ha : Branch c a) :
    treeRatio t x a*(x-a)=treeHom t x-a := by
  unfold treeRatio
  split_ifs with h
  · subst x
    unfold treeHom
    rw [tree_branch_fixed c hc a ha]
    push_cast
    ring
  · have hn : x-a≠0 := sub_ne_zero.mpr h
    unfold treeHom
    rw [add_mul,mul_assoc,div_mul_cancel₀ _ hn]
    push_cast
    ring

theorem treeRatio_base_re (c : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) :
    0≤((treeBase x-a)/(x-a)).re := by
  have h := tree_relative_dot c x a hx ha
  rw [div_eq_mul_inv,Complex.inv_def,←mul_assoc]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  exact mul_nonneg h (inv_nonneg.mpr (Complex.normSq_nonneg _))

theorem treeRatio_base_norm (c : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) :
    ‖(treeBase x-a)/(x-a)‖≤3 := by
  by_cases h : x=a
  · simp [h]
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr h))]
  exact tree_relative_norm c x a hx ha

theorem treeRatio_re (c t : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) (ht : t∈Icc (0:ℝ) 1) :
    0≤(treeRatio t x a).re := by
  unfold treeRatio
  split_ifs
  · simp
  · simp [Complex.mul_re]
    exact add_nonneg (sub_nonneg.mpr ht.2) (mul_nonneg ht.1 (treeRatio_base_re c x a hx ha))

theorem treeRatio_norm (c t : ℝ) (x a : ℂ) (hx : x∈Box c) (ha : Branch c a) (ht : t∈Icc (0:ℝ) 1) :
    ‖treeRatio t x a‖≤3 := by
  unfold treeRatio
  split_ifs
  · norm_num
  · calc
      _ ≤ ‖((1-t:ℝ):ℂ)‖+‖(t:ℂ)*((treeBase x-a)/(x-a))‖ := norm_add_le _ _
      _ = (1-t)+t*‖(treeBase x-a)/(x-a)‖ := by
        rw [norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
           abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      _ ≤ 3 := by nlinarith [mul_le_mul_of_nonneg_left (treeRatio_base_norm c x a hx ha) ht.1,ht.2]

theorem root_norm_le_two (z : ℂ) (hz : ‖z‖≤3) : ‖root z‖≤2 := by
  have h := congrArg norm (root_sq z)
  rw [norm_pow] at h
  nlinarith [norm_nonneg (root z)]

def treeMultiplier (c t : ℝ) (x : ℂ) : ℂ :=
  root (treeRatio t x (-(c:ℂ)))*root (treeRatio t x Complex.I)*root (treeRatio t x (-Complex.I))

theorem treeMultiplier_norm (c t : ℝ) (x : ℂ) (hx : x∈Box c) (ht : t∈Icc (0:ℝ) 1) :
    ‖treeMultiplier c t x‖≤8 := by
  unfold treeMultiplier
  rw [norm_mul,norm_mul]
  have h1 := root_norm_le_two _ (treeRatio_norm c t x _ hx (Or.inl rfl) ht)
  have h2 := root_norm_le_two _ (treeRatio_norm c t x _ hx (Or.inr (Or.inl rfl)) ht)
  have h3 := root_norm_le_two _ (treeRatio_norm c t x _ hx (Or.inr (Or.inr rfl)) ht)
  have h12 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
  nlinarith [mul_le_mul h12 h3 (norm_nonneg _) (by norm_num : (0:ℝ)≤2*2)]

theorem treeLift_sq (c t : ℝ) (hc : 0≤c) (p : Curve c) :
    (p.val.2*treeMultiplier c t p.val.1)^2=Q c (treeHom t p.val.1) := by
  unfold treeMultiplier
  rw [mul_pow,mul_pow,mul_pow,root_sq,root_sq,root_sq,p.property]
  change Q c p.val.1 * (treeRatio t p.val.1 (-(c:ℂ))*treeRatio t p.val.1 Complex.I*treeRatio t p.val.1 (-Complex.I)) = _
  rw [Q_factor,Q_factor]
  have h1 := treeRatio_mul c t hc p.val.1 (-(c:ℂ)) (Or.inl rfl)
  have h2 := treeRatio_mul c t hc p.val.1 Complex.I (Or.inr (Or.inl rfl))
  have h3 := treeRatio_mul c t hc p.val.1 (-Complex.I) (Or.inr (Or.inr rfl))
  rw [sub_neg_eq_add,sub_neg_eq_add] at h1 h3
  rw [←h1,←h2,←h3]
  ring

def treeLift (c : ℝ) (hc : 0≤c) (pt : unitInterval × Over c (Box c)) : Curve c :=
  ⟨(treeHom pt.1 pt.2.val.val.1,pt.2.val.val.2*treeMultiplier c pt.1 pt.2.val.val.1),treeLift_sq c pt.1 hc pt.2.val⟩

theorem treeRatio_fixed (c t : ℝ) (x a : ℂ) (hx : x∈Tree c) : treeRatio t x a=1 := by
  unfold treeRatio
  split_ifs with h
  · rfl
  · rw [treeBase_fixed c x hx,div_self (sub_ne_zero.mpr h)]
    push_cast
    ring

theorem treeLift_fixed (c : ℝ) (hc : 0≤c) (p : Over c (Box c)) (hp : p.val.val.1∈Tree c) (t : unitInterval) :
    treeLift c hc (t,p)=p.val := by
  apply Subtype.ext
  apply Prod.ext
  · exact treeHom_fixed c t p.val.val.1 hp
  · simp [treeLift,treeMultiplier,treeRatio_fixed c _ _ _ hp,root]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.treeLift_sq
#print axioms ThomasYauProjection.treeMultiplier_norm
#print axioms ThomasYauProjection.treeLift_fixed

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths Filter

theorem treeRatio_cont_off (c : ℝ) (a : ℂ) (pt : unitInterval×Over c (Box c)) (h : pt.2.val.val.1≠a) :
    ContinuousAt (fun q : unitInterval×Over c (Box c) => treeRatio q.1 q.2.val.val.1 a) pt := by
  have hx : Continuous (fun q : unitInterval×Over c (Box c) => q.2.val.val.1) := by fun_prop
  have ht : Continuous (fun q : unitInterval×Over c (Box c) => ((q.1:ℝ):ℂ)) := by fun_prop
  have hcl : Continuous (fun q : unitInterval×Over c (Box c) => treeBase q.2.val.val.1) := treeBase_cont.comp hx
  have hf : ContinuousAt (fun q : unitInterval×Over c (Box c) => (1-((q.1:ℝ):ℂ))+
        ((q.1:ℝ):ℂ)*((treeBase q.2.val.val.1-a)/(q.2.val.val.1-a))) pt :=
    (continuous_const.sub ht).continuousAt.add (ht.continuousAt.mul
      ((hcl.sub continuous_const).continuousAt.div (hx.sub continuous_const).continuousAt (sub_ne_zero.mpr h)))
  have he : ∀ᶠ q in 𝓝 pt, q.2.val.val.1≠a := hx.continuousAt.eventually_ne h
  apply hf.congr
  filter_upwards [he] with q hq
  simp [treeRatio,hq]

theorem treeLift_cont (c : ℝ) (hc : 0≤c) : Continuous (treeLift c hc) := by
  apply Continuous.subtype_mk
  have hX : Continuous (fun q : unitInterval×Over c (Box c) => q.2.val.val.1) := by fun_prop
  have hT : Continuous (fun q : unitInterval×Over c (Box c) => ((q.1:ℝ):ℂ)) := by fun_prop
  have hx : Continuous (fun q : unitInterval×Over c (Box c) => treeHom q.1 q.2.val.val.1) := by
    unfold treeHom
    push_cast
    exact ((continuous_const.sub hT).mul hX).add (hT.mul (treeBase_cont.comp hX))
  refine hx.prodMk ?_
  apply continuous_iff_continuousAt.mpr
  intro pt
  have hy : Continuous (fun q : unitInterval×Over c (Box c) => q.2.val.val.2) := by fun_prop
  by_cases h : Q c pt.2.val.val.1=0
  · have hz : pt.2.val.val.2=0 := pow_eq_zero (pt.2.val.property.trans h)
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,hbound⟩ := Metric.continuousAt_iff.mp hy.continuousAt (ε/8) (by positivity)
    refine ⟨δ,hδ,?_⟩
    intro q hq
    have he := hbound hq
    rw [hz,dist_zero_right] at he
    simp only [hz,zero_mul,dist_zero_right,norm_mul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (treeMultiplier_norm c q.1 q.2.val.val.1 q.2.property q.1.property) (norm_nonneg q.2.val.val.2))
      (by linarith)
  · have hn₁ : pt.2.val.val.1≠-(c:ℂ) := fun he => h ((Q_zero_iff c _).mpr (Or.inl he))
    have hn₂ : pt.2.val.val.1≠Complex.I := fun he => h ((Q_zero_iff c _).mpr (Or.inr (Or.inl he)))
    have hn₃ : pt.2.val.val.1≠ -Complex.I := fun he => h ((Q_zero_iff c _).mpr (Or.inr (Or.inr he)))
    have h₁' := ContinuousAt.comp' (f := fun q : unitInterval×Over c (Box c) => treeRatio q.1 q.2.val.val.1 (-(c:ℂ))) (g := root) (root_cont_at (Or.inl (treeRatio_re c pt.1 pt.2.val.val.1 _ pt.2.property (Or.inl rfl) pt.1.property)))
      (treeRatio_cont_off c _ pt hn₁)
    have h₂' := ContinuousAt.comp' (f := fun q : unitInterval×Over c (Box c) => treeRatio q.1 q.2.val.val.1 Complex.I) (g := root) (root_cont_at (Or.inl (treeRatio_re c pt.1 pt.2.val.val.1 _ pt.2.property (Or.inr (Or.inl rfl)) pt.1.property)))
      (treeRatio_cont_off c _ pt hn₂)
    have h₃' := ContinuousAt.comp' (f := fun q : unitInterval×Over c (Box c) => treeRatio q.1 q.2.val.val.1 (-Complex.I)) (g := root) (root_cont_at (Or.inl (treeRatio_re c pt.1 pt.2.val.val.1 _ pt.2.property (Or.inr (Or.inr rfl)) pt.1.property)))
      (treeRatio_cont_off c _ pt hn₃)
    exact hy.continuousAt.mul ((h₁'.mul h₂').mul h₃')

theorem treeHom_mem_box (c : ℝ) (x : ℂ) (hx : x∈Box c) (t : unitInterval) :
    treeHom t x∈Box c := by
  have hy := (treeBase_mem c x hx).1
  have ht0 := t.property.1
  have ht1 : 0≤1-(t:ℝ) := sub_nonneg.mpr t.property.2
  change -c≤(treeHom t x).re ∧ (treeHom t x).re≤0 ∧ -1≤(treeHom t x).im ∧ (treeHom t x).im≤1
  simp [treeHom,Complex.mul_re,Complex.mul_im]
  refine ⟨?_,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 ht1,mul_le_mul_of_nonneg_left hy.1 ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.1 ht1,mul_le_mul_of_nonneg_left hy.2.1 ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.1 ht1,mul_le_mul_of_nonneg_left hy.2.2.1 ht0]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2.2.2 ht1,mul_le_mul_of_nonneg_left hy.2.2.2 ht0]

def treeLiftBox (c : ℝ) (hc : 0≤c) (pt : unitInterval×Over c (Box c)) : Over c (Box c) :=
  ⟨treeLift c hc pt,treeHom_mem_box c pt.2.val.val.1 pt.2.property pt.1⟩

theorem treeRatio_origin (x a : ℂ) : treeRatio 0 x a=1 := by simp [treeRatio]

theorem treeLift_origin (c : ℝ) (hc : 0≤c) (p : Over c (Box c)) : treeLift c hc (0,p)=p.val := by
  apply Subtype.ext
  simp [treeLift,treeHom,treeMultiplier,treeRatio_origin,root]

theorem treeLift_terminal (c : ℝ) (hc : 0≤c) (p : Over c (Box c)) :
    (treeLift c hc (1,p)).val.1∈Tree c := by
  change treeHom 1 p.val.val.1∈Tree c
  simpa [treeHom] using treeBase_mem c p.val.val.1 p.property

def treeRetract (c : ℝ) (hc : 0≤c) : C(Over c (Box c), Over c (Tree c)) where
  toFun p := ⟨treeLift c hc (1,p),treeLift_terminal c hc p⟩
  continuous_toFun := ((treeLift_cont c hc).comp (continuous_const.prodMk continuous_id)).subtype_mk _

def treeIncl (c : ℝ) : C(Over c (Tree c), Over c (Box c)) where
  toFun p := ⟨p.val,p.property.1⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

theorem treeRetract_left_inv (c : ℝ) (hc : 0≤c) (p : Over c (Tree c)) :
   treeRetract c hc (treeIncl c p)=p := by
  apply Subtype.ext
  exact treeLift_fixed c hc (treeIncl c p) p.property 1

def actual_tree_strong_homotopy (c : ℝ) (hc : 0≤c) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Over c (Box c))) ((treeIncl c).comp (treeRetract c hc))
      {p : Over c (Box c) | p.val.val.1∈Tree c} where
  toFun := treeLiftBox c hc
  continuous_toFun := (treeLift_cont c hc).subtype_mk _
  map_zero_left := fun p => Subtype.ext (treeLift_origin c hc p)
  map_one_left := fun _ => rfl
  prop' t p hp := Subtype.ext (treeLift_fixed c hc p hp t)

end ThomasYauProjection
end
#print axioms ThomasYauProjection.treeLift_cont
#print axioms ThomasYauProjection.actual_tree_strong_homotopy
#print axioms ThomasYauProjection.treeRetract_left_inv

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths

def globalTreeRetract (c : ℝ) (hc : 0≤c) : C(Curve c, Over c (Tree c)) :=
  (treeRetract c hc).comp (boxRetract c hc)

def globalTreeIncl (c : ℝ) : C(Over c (Tree c), Curve c) := (boxIncl c).comp (treeIncl c)

theorem globalTreeRetract_left_inv (c : ℝ) (hc : 0≤c) (p : Over c (Tree c)) :
    globalTreeRetract c hc (globalTreeIncl c p)=p := by
  change treeRetract c hc (boxRetract c hc (boxIncl c (treeIncl c p)))=p
  rw [boxRetract_left_inv,treeRetract_left_inv]

def wholeCurve_to_tree (c : ℝ) (hc : 0≤c) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Curve c)) ((globalTreeIncl c).comp (globalTreeRetract c hc))
      {p : Curve c | p.val.1∈Tree c} := by
  let H₁ : ContinuousMap.HomotopyRel (ContinuousMap.id (Curve c)) ((boxIncl c).comp (boxRetract c hc))
      {p : Curve c | p.val.1∈Tree c} :=
    { toFun := boxLift c hc
      continuous_toFun := boxLift_cont c hc
      map_zero_left := boxLift_origin c hc
      map_one_left := fun _ => rfl
      prop' := fun t p hp => boxLift_fixed c hc p hp.1 t }
  let H₂ : ContinuousMap.HomotopyRel ((boxIncl c).comp (boxRetract c hc)) ((globalTreeIncl c).comp (globalTreeRetract c hc))
      {p : Curve c | p.val.1∈Tree c} :=
    { toFun := fun q => treeLift c hc (q.1,boxRetract c hc q.2)
      continuous_toFun := (treeLift_cont c hc).comp (continuous_fst.prodMk ((boxRetract c hc).continuous.comp continuous_snd))
      map_zero_left := fun p => treeLift_origin c hc (boxRetract c hc p)
      map_one_left := fun _ => rfl
      prop' := by
        intro t p hp
        have he : (boxRetract c hc p).val=p := boxLift_fixed c hc p hp.1 1
        exact treeLift_fixed c hc (boxRetract c hc p) (by rw [he]; exact hp) t }
  exact H₁.trans H₂

end ThomasYauProjection
end
#print axioms ThomasYauProjection.wholeCurve_to_tree
#print axioms ThomasYauProjection.globalTreeRetract_left_inv

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths ThomasYauLocal

def branchVertex (c : ℝ) (i : Fin 3) : ℂ :=
  if i=0 then -(c:ℂ) else if i=1 then Complex.I else -Complex.I

def edgePlus (c : ℝ) (hc : 0≤c) (i : Fin 3) (t : unitInterval) : Curve c :=
  if i=0 then horizontal c hc (unitInterval.symm t)
  else if i=1 then up c hc t else conjugate c (up c hc t)

def graphEdge (c : ℝ) (hc : 0≤c) (i : Fin 3) (s : Bool) (t : unitInterval) : Curve c :=
  if s then ThomasYauClosedPaths.flip c (edgePlus c hc i t) else edgePlus c hc i t

theorem edgePlus_proj (c : ℝ) (hc : 0≤c) (i : Fin 3) (t : unitInterval) :
    (edgePlus c hc i t).val.1=((t:ℝ):ℂ)*branchVertex c i := by
  unfold edgePlus branchVertex
  split_ifs with h₀ h₁
  · change ((hx c (1-(t:ℝ)):ℝ):ℂ) = _
    unfold hx
    push_cast
    ring
  · rfl
  · simp [conjugate,up]

theorem graphEdge_proj (c : ℝ) (hc : 0≤c) (i : Fin 3) (s : Bool) (t : unitInterval) :
    (graphEdge c hc i s t).val.1=((t:ℝ):ℂ)*branchVertex c i := by
  cases s <;> simp [graphEdge,ThomasYauClosedPaths.flip,edgePlus_proj]

theorem edgePlus_cont (c : ℝ) (hc : 0≤c) (i : Fin 3) : Continuous (edgePlus c hc i) := by
  unfold edgePlus
  split_ifs
  · exact (continuous_horizontal c hc).comp unitInterval.continuous_symm
  · exact continuous_up c hc
  · exact (continuous_conjugate c).comp (continuous_up c hc)

theorem graphEdge_cont (c : ℝ) (hc : 0≤c) (i : Fin 3) (s : Bool) : Continuous (graphEdge c hc i s) := by
  cases s
  · exact edgePlus_cont c hc i
  · exact (continuous_flip c).comp (edgePlus_cont c hc i)

theorem branch_vertex_Q_zero (c : ℝ) (i : Fin 3) : Q c (branchVertex c i)=0 := by
  unfold branchVertex
  split_ifs <;> simp [Q_zero_iff]

theorem graphEdge_end (c : ℝ) (hc : 0≤c) (i : Fin 3) (s : Bool) :
    (graphEdge c hc i s 1).val=(branchVertex c i,0) := by
  have hx := graphEdge_proj c hc i s 1
  simp at hx
  have hy := (graphEdge c hc i s 1).property
  rw [hx] at hy
  change (graphEdge c hc i s 1).val.2^2=Q c (branchVertex c i) at hy
  exact Prod.ext hx (pow_eq_zero (hy.trans (branch_vertex_Q_zero c i)))

theorem edgePlus_center (c : ℝ) (hc : 0≤c) (i : Fin 3) :
    (edgePlus c hc i 0).val=((0:ℂ),((Real.sqrt c:ℝ):ℂ)) := by
  unfold edgePlus
  split_ifs with h0 h1
  · simp [horizontal,hx,horizontalF]
  · rw [←common_endpoint c hc]
    simp [horizontal,hx,horizontalF]
  · rw [←common_endpoint c hc]
    simp [conjugate,horizontal,hx,horizontalF]

theorem graphEdge_center (c : ℝ) (hc : 0≤c) (i : Fin 3) (s : Bool) :
    (graphEdge c hc i s 0).val=(0, if s then -((Real.sqrt c:ℝ):ℂ) else ((Real.sqrt c:ℝ):ℂ)) := by
  cases s
  · exact edgePlus_center c hc i
  · change (((edgePlus c hc i 0).val.1, -(edgePlus c hc i 0).val.2)) = _
    rw [edgePlus_center]
    rfl

theorem branch_ray_in_tree (c : ℝ) (hc : 0≤c) (i : Fin 3) (t : unitInterval) :
    ((t:ℝ):ℂ)*branchVertex c i∈Tree c := by
  unfold branchVertex
  split_ifs with h0 h1
  · have hr : (((t:ℝ):ℂ)*(-(c:ℂ))).re=(t:ℝ)*(-c) := by simp [Complex.mul_re]
    have hi : (((t:ℝ):ℂ)*(-(c:ℂ))).im=0 := by simp [Complex.mul_im]
    change (-c≤(((t:ℝ):ℂ)*(-(c:ℂ))).re ∧ (((t:ℝ):ℂ)*(-(c:ℂ))).re≤0 ∧
      -1≤(((t:ℝ):ℂ)*(-(c:ℂ))).im ∧ (((t:ℝ):ℂ)*(-(c:ℂ))).im≤1) ∧
      ((((t:ℝ):ℂ)*(-(c:ℂ))).re=0 ∨ (((t:ℝ):ℂ)*(-(c:ℂ))).im=0)
    rw [hr,hi]
    exact ⟨⟨by nlinarith [mul_le_mul_of_nonneg_left t.property.2 hc],
      by nlinarith [mul_nonneg hc t.property.1],by norm_num,by norm_num⟩,Or.inr rfl⟩
  · simp [Tree,Box,Complex.mul_re,Complex.mul_im,hc,t.property.1,t.property.2]
    linarith [t.property.1]
  · simp [Tree,Box,Complex.mul_re,Complex.mul_im,hc,t.property.1,t.property.2]
    linarith [t.property.1,t.property.2]

theorem tree_ray_cover (c : ℝ) (hc : 0<c) (x : ℂ) (hx : x∈Tree c) :
    ∃ i : Fin 3, ∃ t : unitInterval, x=((t:ℝ):ℂ)*branchVertex c i := by
  rcases hx.2 with hr|hi
  · by_cases hp : 0≤x.im
    · refine ⟨1,⟨x.im,hp,hx.1.2.2.2⟩,?_⟩
      apply Complex.ext <;> simp [branchVertex,Complex.mul_re,Complex.mul_im,hr]
    · refine ⟨2,⟨-x.im,by linarith,by linarith [hx.1.2.2.1]⟩,?_⟩
      apply Complex.ext <;> simp [branchVertex,Complex.mul_re,Complex.mul_im,hr]
  · refine ⟨0,⟨-x.re/c,div_nonneg (by linarith [hx.1.2.1]) hc.le,
      (div_le_iff₀ hc).mpr (by linarith [hx.1.1])⟩,?_⟩
    apply Complex.ext
    · simp [branchVertex,Complex.mul_re]
      field_simp
    · simp [branchVertex,Complex.mul_im,hi]

theorem actual_graph_coverage (c : ℝ) (hc : 0<c) (p : Curve c) :
    p.val.1∈Tree c ↔ ∃ i : Fin 3, ∃ s : Bool, ∃ t : unitInterval, graphEdge c hc.le i s t=p := by
  constructor
  · intro hp
    obtain ⟨i,t,ht⟩ := tree_ray_cover c hc p.val.1 hp
    have he : (edgePlus c hc.le i t).val.1=p.val.1 := (edgePlus_proj c hc.le i t).trans ht.symm
    have hy : p.val.2^2=(edgePlus c hc.le i t).val.2^2 := by
      rw [p.property,(edgePlus c hc.le i t).property,he]
    rcases (square_fiber_exact _ _).mp hy with h|h
    · refine ⟨i,false,t,?_⟩
      apply Subtype.ext
      exact Prod.ext he h.symm
    · refine ⟨i,true,t,?_⟩
      apply Subtype.ext
      exact Prod.ext he h.symm
  · rintro ⟨i,s,t,rfl⟩
    rw [graphEdge_proj]
    exact branch_ray_in_tree c hc.le i t

end ThomasYauProjection
end
#print axioms ThomasYauProjection.graphEdge_center
#print axioms ThomasYauProjection.graphEdge_end
#print axioms ThomasYauProjection.actual_graph_coverage

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths

theorem branchVertex_ne_zero (c : ℝ) (hc : 0<c) (i : Fin 3) : branchVertex c i≠0 := by
  unfold branchVertex
  split_ifs <;> simp [hc.ne']

theorem branch_ray_collision (c : ℝ) (hc : 0<c) (i j : Fin 3) (t u : unitInterval)
    (h : ((t:ℝ):ℂ)*branchVertex c i = ((u:ℝ):ℂ)*branchVertex c j) :
    t=u ∧ (i=j ∨ t=0) := by
  by_cases hij : i=j
  · subst j
    exact ⟨Subtype.ext (Complex.ofReal_injective (mul_right_cancel₀ (branchVertex_ne_zero c hc i) h)),Or.inl rfl⟩
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  have ht := t.property.1
  have hu := u.property.1
  have htc := mul_nonneg ht hc.le
  have huc := mul_nonneg hu hc.le
  have htpos : (t:ℝ)≠0 → 0<(t:ℝ)*c := fun h => mul_pos (lt_of_le_of_ne ht h.symm) hc
  have hupos : (u:ℝ)≠0 → 0<(u:ℝ)*c := fun h => mul_pos (lt_of_le_of_ne hu h.symm) hc
  have hzero : (t:ℝ)=0 ∧ (u:ℝ)=0 := by
    fin_cases i <;> fin_cases j <;> norm_num [branchVertex,Complex.mul_re,Complex.mul_im] at hr hi hij
    all_goals
      constructor
      · first
        | linarith
        | exact congrArg (fun v : unitInterval => (v:ℝ)) (hr.resolve_right hc.ne')
        | exact congrArg (fun v : unitInterval => (v:ℝ)) hi
      · first
        | linarith
        | exact congrArg (fun v : unitInterval => (v:ℝ)) (hr.resolve_right hc.ne')
        | exact congrArg (fun v : unitInterval => (v:ℝ)) hi
  have ht0 : t=0 := Subtype.ext hzero.1
  have hu0 : u=0 := Subtype.ext hzero.2
  exact ⟨ht0.trans hu0.symm,Or.inr ht0⟩

theorem branch_ray_no_branch (c : ℝ) (hc : 0<c) (i : Fin 3) (t : unitInterval) (ht : t≠1) :
    Q c (((t:ℝ):ℂ)*branchVertex c i)≠0 := by
  intro he
  obtain ⟨j,hj⟩ : ∃ j : Fin 3, ((t:ℝ):ℂ)*branchVertex c i=branchVertex c j := by
    rcases (Q_zero_iff c _).mp he with h|h|h
    · exact ⟨0,by simpa [branchVertex] using h⟩
    · exact ⟨1,by simpa [branchVertex] using h⟩
    · exact ⟨2,by simpa [branchVertex] using h⟩
  have hj' : ((t:ℝ):ℂ)*branchVertex c i=((1:ℝ):ℂ)*branchVertex c j := by simpa using hj
  exact ht (branch_ray_collision c hc i j t 1 hj').1

theorem graphEdge_injective (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) :
    Function.Injective (graphEdge c hc.le i s) := by
  intro t u h
  have he := congrArg (fun p : Curve c => p.val.1) h
  change (graphEdge c hc.le i s t).val.1=(graphEdge c hc.le i s u).val.1 at he
  rw [graphEdge_proj,graphEdge_proj] at he
  exact (branch_ray_collision c hc i i t u he).1

theorem graphEdge_collision (c : ℝ) (hc : 0<c) (i j : Fin 3) (s r : Bool) (t u : unitInterval) :
    graphEdge c hc.le i s t = graphEdge c hc.le j r u ↔
      t=u ∧ ((t=0 ∧ s=r) ∨ (i=j ∧ (s=r ∨ t=1))) := by
  constructor
  · intro h
    have he := congrArg (fun p : Curve c => p.val.1) h
    change (graphEdge c hc.le i s t).val.1=(graphEdge c hc.le j r u).val.1 at he
    rw [graphEdge_proj,graphEdge_proj] at he
    obtain ⟨rfl,hray⟩ := branch_ray_collision c hc i j t u he
    refine ⟨rfl,?_⟩
    by_cases ht0 : t=0
    · left
      refine ⟨ht0,?_⟩
      subst t
      have hh := congrArg Subtype.val h
      rw [graphEdge_center,graphEdge_center] at hh
      have hyy := congrArg (fun z : (ℂ × ℂ) => Complex.re z.2) hh
      have hp := Real.sqrt_pos.2 hc
      cases s <;> cases r <;> simp at hyy ⊢ <;> linarith
    · right
      have hij := hray.resolve_right ht0
      subst j
      refine ⟨rfl,?_⟩
      by_cases ht1 : t=1
      · exact Or.inr ht1
      · left
        by_contra hs
        cases s <;> cases r <;> simp at hs
        all_goals
          have hh := congrArg (fun p : Curve c => p.val.2) h
          simp [graphEdge,ThomasYauClosedPaths.flip] at hh
          have hz : (edgePlus c hc.le i t).val.2=0 := by
            first | linear_combination hh / 2 | linear_combination -hh / 2
          have hQ := (edgePlus c hc.le i t).property
          rw [hz,edgePlus_proj] at hQ
          exact branch_ray_no_branch c hc i t ht1 (by simpa [Q] using hQ.symm)
  · rintro ⟨rfl,h|h⟩
    · rcases h with ⟨rfl,rfl⟩
      apply Subtype.ext
      rw [graphEdge_center,graphEdge_center]
    · rcases h with ⟨rfl,rfl|rfl⟩
      · rfl
      · apply Subtype.ext
        rw [graphEdge_end,graphEdge_end]

end ThomasYauProjection
end
#print axioms ThomasYauProjection.graphEdge_injective
#print axioms ThomasYauProjection.graphEdge_collision

noncomputable section
namespace ThomasYauProjection
open Set ThomasYauClosedPaths

abbrev SixIntervals := (Fin 3 × Bool) × unitInterval

def GraphRel (p q : SixIntervals) : Prop :=
  p.2=q.2 ∧ ((p.2=0 ∧ p.1.2=q.1.2) ∨ (p.1.1=q.1.1 ∧ (p.1.2=q.1.2 ∨ p.2=1)))

theorem graphRel_iff (c : ℝ) (hc : 0<c) (p q : SixIntervals) :
    GraphRel p q ↔ graphEdge c hc.le p.1.1 p.1.2 p.2=graphEdge c hc.le q.1.1 q.1.2 q.2 :=
  (graphEdge_collision c hc _ _ _ _ _ _).symm

def graphSetoid : Setoid SixIntervals where
  r := GraphRel
  iseqv := {
    refl := fun p => (graphRel_iff 1 (by norm_num) p p).mpr rfl
    symm := fun h => (graphRel_iff 1 (by norm_num) _ _).mpr ((graphRel_iff 1 (by norm_num) _ _).mp h).symm
    trans := fun h₁ h₂ => (graphRel_iff 1 (by norm_num) _ _).mpr
      (((graphRel_iff 1 (by norm_num) _ _).mp h₁).trans ((graphRel_iff 1 (by norm_num) _ _).mp h₂)) }

abbrev SixEdgeGraph := Quotient graphSetoid

def actualGraphParam (c : ℝ) (hc : 0<c) (p : SixIntervals) : Over c (Tree c) :=
  ⟨graphEdge c hc.le p.1.1 p.1.2 p.2,(actual_graph_coverage c hc _).mpr ⟨_,_,_,rfl⟩⟩

theorem actualGraphParam_cont (c : ℝ) (hc : 0<c) : Continuous (actualGraphParam c hc) := by
  apply Continuous.subtype_mk
  apply continuous_prod_of_discrete_left.mpr
  intro p
  exact graphEdge_cont c hc.le p.1 p.2

def graphMap (c : ℝ) (hc : 0<c) : SixEdgeGraph → Over c (Tree c) :=
  Quotient.lift (actualGraphParam c hc) (fun p q h => Subtype.ext ((graphRel_iff c hc p q).mp h))

theorem graphMap_cont (c : ℝ) (hc : 0<c) : Continuous (graphMap c hc) :=
  continuous_quot_lift _ (actualGraphParam_cont c hc)

theorem graphMap_surj (c : ℝ) (hc : 0<c) : Function.Surjective (graphMap c hc) := by
  intro p
  obtain ⟨i,s,t,h⟩ := (actual_graph_coverage c hc p.val).mp p.property
  exact ⟨Quotient.mk graphSetoid ((i,s),t),Subtype.ext h⟩

theorem graphMap_inj (c : ℝ) (hc : 0<c) : Function.Injective (graphMap c hc) := by
  intro p q
  refine Quotient.inductionOn₂ p q ?_
  intro a b h
  apply Quotient.sound
  apply (graphRel_iff c hc a b).mpr
  exact congrArg Subtype.val h

def actualGraphHomeo (c : ℝ) (hc : 0<c) : SixEdgeGraph ≃ₜ Over c (Tree c) :=
  ((graphMap_cont c hc).isClosedEmbedding (graphMap_inj c hc)).isEmbedding.toHomeomorphOfSurjective (graphMap_surj c hc)

theorem actual_graph_five_vertices_distinct (c : ℝ) (hc : 0<c) :
    Function.Injective (fun v : Bool ⊕ Fin 3 =>
      match v with
      | Sum.inl s => graphEdge c hc.le 0 s 0
      | Sum.inr i => graphEdge c hc.le i false 1) := by
  intro a b h
  cases a with
  | inl s =>
    cases b with
    | inl r =>
      have he := (graphEdge_collision c hc 0 0 s r 0 0).mp h
      simp at he
      exact congrArg Sum.inl he
    | inr i =>
      have he := (graphEdge_collision c hc 0 i s false 0 1).mp h
      exact False.elim (by exact zero_ne_one he.1)
  | inr i =>
    cases b with
    | inl r =>
      have he := (graphEdge_collision c hc i 0 false r 1 0).mp h
      exact False.elim (by exact one_ne_zero he.1)
    | inr j =>
      have he := (graphEdge_collision c hc i j false false 1 1).mp h
      simp at he
      exact congrArg Sum.inr he

end ThomasYauProjection
end
#print axioms ThomasYauProjection.actualGraphHomeo
#print axioms ThomasYauProjection.actual_graph_five_vertices_distinct
