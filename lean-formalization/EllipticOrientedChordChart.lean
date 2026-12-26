import EllipticTorusIntegralLoopHom
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def commonScaledBranch (c s : ℝ) : ℂ := -(c:ℂ)*(s:ℂ)^2
def commonScaledG (s : ℝ) (x : ℂ) : ℂ := root (x^2+(s:ℂ)^4)
def commonScaledU (s : ℝ) : Set ℂ := {x | 0<(x^2+(s:ℂ)^4).re}

theorem commonScaledU_open (s : ℝ) : IsOpen (commonScaledU s) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))

theorem commonScaledBranch_mem (c s : ℝ) (hs : s≠0) :
    commonScaledBranch c s∈commonScaledU s := by
  change 0<((commonScaledBranch c s)^2+(s:ℂ)^4).re
  have hs4 : 0<s^4 := by convert sq_pos_of_ne_zero (pow_ne_zero 2 hs) using 1; ring
  have hp : 0≤c^2*s^4 := mul_nonneg (sq_nonneg _) (le_of_lt hs4)
  norm_num [commonScaledBranch,pow_succ,Complex.mul_re,Complex.mul_im]
  nlinarith

theorem commonScaledG_hol (s : ℝ) : DifferentiableOn ℂ (commonScaledG s) (commonScaledU s) := by
  intro x hx
  unfold commonScaledG root
  have h : DifferentiableAt ℂ (fun x : ℂ => x^2+(s:ℂ)^4) x := by fun_prop
  exact (h.cpow_const (Or.inl hx)).differentiableWithinAt

theorem commonScaledG_properties (c s : ℝ) (x : ℂ) (hx : x∈commonScaledU s) :
    commonScaledG s x≠0 ∧ ∀ y : ℂ, y^2=scaledQ c s x ↔
      (y/commonScaledG s x)^2=x-commonScaledBranch c s := by
  have hn : x^2+(s:ℂ)^4≠0 := by
    intro h
    change 0<(x^2+(s:ℂ)^4).re at hx
    rw [h,Complex.zero_re] at hx
    exact lt_irrefl _ hx
  have hsq : commonScaledG s x ^ 2 = x^2+(s:ℂ)^4 := root_sq _
  refine ⟨fun h => hn (by rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hsq; exact hsq.symm),?_⟩
  intro y
  rw [div_pow,hsq,div_eq_iff hn]
  unfold scaledQ commonScaledBranch
  rw [neg_mul,sub_neg_eq_add]

def commonScaledChart (c s : ℝ) : AffineComplexChart c s :=
  branchComplexChart c s (commonScaledBranch c s) (commonScaledU s) (commonScaledU_open s)
    (commonScaledG s) (commonScaledG_hol s) (commonScaledG_properties c s)

theorem commonScaledG_conj (s : ℝ) (x : ℂ) (hx : x∈commonScaledU s) :
    commonScaledG s (starRingEnd ℂ x)=starRingEnd ℂ (commonScaledG s x) := by
  have ha : (x^2+(s:ℂ)^4).arg≠Real.pi := Complex.slitPlane_arg_ne_pi (Or.inl hx)
  unfold commonScaledG root
  rw [show (starRingEnd ℂ x)^2+(s:ℂ)^4=starRingEnd ℂ (x^2+(s:ℂ)^4) by simp]
  rw [Complex.conj_cpow _ _ ha]
  rw [map_inv₀,show starRingEnd ℂ (2:ℂ)=2 by rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num]; exact Complex.conj_ofReal _]

theorem chordInput_common_mem (c s : ℝ) (hc : 0≤c) (hs : s≠0)
    (upper : Bool) (t : unitInterval) (ht : (t:ℝ)<1) :
    (scale c s (chordHalf c hc upper t)).val.1∈commonScaledU s := by
  have hs4 : 0<s^4 := by convert sq_pos_of_ne_zero (pow_ne_zero 2 hs) using 1; ring
  have ht2 : 0<1-t.val^2 := by nlinarith [mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)]
  have hpos : 0<s^4*(c^2*(1-t.val)^2+(1-t.val^2)) := mul_pos hs4
    (add_pos_of_nonneg_of_pos (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ht2)
  change 0<(((s:ℂ)^2*(chordHalf c hc upper t).val.1)^2+(s:ℂ)^4).re
  rw [chordHalf_proj]
  cases upper <;> norm_num [chordUp,chordDown,pow_succ,Complex.mul_re,Complex.mul_im] <;> nlinarith [hpos]

def chordLocalW (c s : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) : ℂ :=
  let p := scale c s (chordHalf c hc upper t)
  p.val.2/commonScaledG s p.val.1

theorem chordLocalW_sq (c s : ℝ) (hc : 0≤c) (hs : s≠0)
    (upper : Bool) (t : unitInterval) (ht : (t:ℝ)<1) :
    chordLocalW c s hc upper t ^ 2 =
      (t.val:ℂ)*((s:ℂ)^2*((c:ℂ)+(if upper then Complex.I else -Complex.I))) := by
  let p := scale c s (chordHalf c hc upper t)
  have he := ((commonScaledG_properties c s p.val.1 (chordInput_common_mem c s hc hs upper t ht)).2 p.val.2).mp p.property
  change chordLocalW c s hc upper t ^2 = _ at he ⊢
  rw [he]
  change (s:ℂ)^2*(chordHalf c hc upper t).val.1-commonScaledBranch c s=_
  rw [chordHalf_proj]
  cases upper <;> simp [chordUp,chordDown,commonScaledBranch] <;> ring

theorem chordLocalW_conj (c s : ℝ) (hc : 0≤c) (hs : s≠0) (t : unitInterval) (ht : (t:ℝ)<1) :
    chordLocalW c s hc false t=starRingEnd ℂ (chordLocalW c s hc true t) := by
  have hm := chordInput_common_mem c s hc hs true t ht
  have h1 : (scale c s (chordHalf c hc false t)).val.1=starRingEnd ℂ (scale c s (chordHalf c hc true t)).val.1 := by
    simp [scale,chordHalf,conjugate]
  have h2 : (scale c s (chordHalf c hc false t)).val.2=starRingEnd ℂ (scale c s (chordHalf c hc true t)).val.2 := by
    simp [scale,chordHalf,conjugate]
  unfold chordLocalW
  dsimp only
  rw [h1,h2,commonScaledG_conj _ _ hm,map_div₀]

theorem chordLocalW_contOn (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool) :
    ContinuousOn (chordLocalW c s hc upper) {t : unitInterval | (t:ℝ)<1} := by
  let p : unitInterval → Scaled c s := fun t => scale c s (chordHalf c hc upper t)
  have hp : Continuous p := (continuous_scale c s).comp (chordHalf_cont c hc upper)
  have hx : Continuous (fun t => (p t).val.1) := continuous_fst.comp (continuous_subtype_val.comp hp)
  have hy : Continuous (fun t => (p t).val.2) := continuous_snd.comp (continuous_subtype_val.comp hp)
  have hm : MapsTo (fun t => (p t).val.1) {t : unitInterval | (t:ℝ)<1} (commonScaledU s) :=
    fun t ht => chordInput_common_mem c s hc hs upper t ht
  exact hy.continuousOn.div ((commonScaledG_hol s).continuousOn.comp hx.continuousOn hm)
    (fun t ht => (commonScaledG_properties c s _ (hm ht)).1)

def orientedChordDirection (c s : ℝ) (hc : 0≤c) : ℂ :=
  chordLocalW c s hc true ⟨1/2,by norm_num,by norm_num⟩ / (Real.sqrt (1/2:ℝ):ℂ)

theorem orientedChordDirection_sq (c s : ℝ) (hc : 0≤c) (hs : s≠0) :
    orientedChordDirection c s hc ^ 2 = (s:ℂ)^2*((c:ℂ)+Complex.I) := by
  unfold orientedChordDirection
  rw [div_pow,chordLocalW_sq c s hc hs _ _ (by norm_num)]
  have hsqrt : ((Real.sqrt (1/2:ℝ):ℝ):ℂ)^2=(1/2:ℂ) := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (by norm_num : 0≤(1/2:ℝ))]
    norm_num
  rw [hsqrt]
  norm_num

-- Positive outgoing upper and lower directions in the actual complex branch chart.
def orientedChordDet (a b : ℂ) : ℝ := a.re*b.im-a.im*b.re

theorem orientedChordDirection_negative (c s : ℝ) (hc : 0≤c) (hs : s≠0) :
    orientedChordDet (orientedChordDirection c s hc)
      (starRingEnd ℂ (orientedChordDirection c s hc))= -s^2 := by
  have h := congrArg Complex.im (orientedChordDirection_sq c s hc hs)
  simp [pow_two,Complex.mul_im,Complex.mul_re] at h
  simp [orientedChordDet, Complex.conj_re,Complex.conj_im]
  linarith

#print axioms commonScaledChart
#print axioms orientedChordDirection_negative
end ThomasYauInner
