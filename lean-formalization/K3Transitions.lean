import K3ModelLocal
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauK3IFT
namespace ThomasYauTransitions

def crossW (q : E) : E := (q.1⁻¹,-q.1⁻¹^4*q.2.1,Complex.I*q.1⁻¹^6*q.2.2)
def crossY (q : E) : E := (q.1⁻¹,Complex.I*q.1^2*q.2.1,-Complex.I*q.1^6*q.2.2)
def wToY (q : E) : E := (q.1,q.2.1/q.2.2,q.2.2⁻¹)
def yToW (q : E) : E := (q.1,q.2.1/q.2.2,q.2.2⁻¹)
abbrev tNonzero : Set E := {q | q.1≠0}
abbrev lastNonzero : Set E := {q | q.2.2≠0}

theorem contDiff_crossW : ContDiffOn ℂ ⊤ crossW tNonzero := by
  have ht : ContDiff ℂ ⊤ (@Prod.fst ℂ (ℂ × ℂ)) := contDiff_fst
  have hx : ContDiff ℂ ⊤ (fun p : E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℂ ⊤ (fun p : E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hi : ContDiffOn ℂ ⊤ (fun p : E => p.1⁻¹) tNonzero :=
    ht.contDiffOn.inv (fun p hp => hp)
  unfold crossW
  exact hi.prodMk (((hi.pow 4).neg.mul hx.contDiffOn).prodMk
    ((contDiff_const.contDiffOn.mul (hi.pow 6)).mul hy.contDiffOn))

theorem contDiff_crossY : ContDiffOn ℂ ⊤ crossY tNonzero := by
  have ht : ContDiff ℂ ⊤ (@Prod.fst ℂ (ℂ × ℂ)) := contDiff_fst
  have hx : ContDiff ℂ ⊤ (fun p : E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℂ ⊤ (fun p : E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hi : ContDiffOn ℂ ⊤ (fun p : E => p.1⁻¹) tNonzero :=
    ht.contDiffOn.inv (fun p hp => hp)
  unfold crossY
  exact hi.prodMk (((contDiff_const.mul (ht.pow 2)).mul hx).contDiffOn.prodMk
    (((contDiff_const.mul (ht.pow 6)).mul hy).contDiffOn))

theorem contDiff_wToY : ContDiffOn ℂ ⊤ wToY lastNonzero := by
  have ht : ContDiff ℂ ⊤ (@Prod.fst ℂ (ℂ × ℂ)) := contDiff_fst
  have hx : ContDiff ℂ ⊤ (fun p : E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℂ ⊤ (fun p : E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hi : ContDiffOn ℂ ⊤ (fun p : E => p.2.2⁻¹) lastNonzero :=
    hy.contDiffOn.inv (fun p hp => hp)
  unfold wToY
  exact ht.contDiffOn.prodMk ((hx.contDiffOn.div hy.contDiffOn (fun p hp => hp)).prodMk hi)

theorem contDiff_yToW : ContDiffOn ℂ ⊤ yToW lastNonzero := contDiff_wToY

def tripleW (p : AllCharts) : E := (affineT p, affineX p, affineY p)
def tripleY (p : AllCharts) : E := (affineT p, yChartZ p, yChartW p)

theorem actualCrossW (p : AllCharts) (ht : base p≠0) :
    tripleW (swapRepE false p)=crossW (tripleW p) := by
  cases p with
  | inl p =>
    simp [tripleW,affineT,affineX,affineY,side,base,fiber,crossW,swapRepE,swapChartE,twistFiber,twistY]
    constructor <;> ring
  | inr p =>
    have ht' : p.val.1≠0 := ht
    simp [tripleW,affineT,affineX,affineY,side,base,fiber,crossW,swapRepE,swapChartE,twistFiber,twistY]
    have h4 : p.val.1^4*p.val.1⁻¹^4=1 := by rw [← mul_pow,mul_inv_cancel₀ ht',one_pow]
    have h6 : p.val.1^6*p.val.1⁻¹^6=1 := by rw [← mul_pow,mul_inv_cancel₀ ht',one_pow]
    constructor <;> field_simp [ht'] <;> ring_nf <;> simp [mul_assoc,h4,h6,mul_inv_cancel₀ (pow_ne_zero 4 ht'),mul_inv_cancel₀ (pow_ne_zero 6 ht')]

theorem actualCrossY (p : AllCharts) (ht : base p≠0) :
    tripleY (swapRepE false p)=crossY (tripleY p) := by
  cases p with
  | inl p =>
    simp [tripleY,affineT,yChartZ,yChartW,side,base,fiber,crossY,swapRepE,swapChartE,twistFiber,twistY]
    -- divide by i, which equals multiplication by -i
    by_cases hz : p.val.2.2.1=0
    · simp [hz]
    · constructor <;> field_simp [hz,Complex.I_ne_zero] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring
  | inr p =>
    have ht' : p.val.1≠0 := ht
    simp [tripleY,affineT,yChartZ,yChartW,side,base,fiber,crossY,swapRepE,swapChartE,twistFiber,twistY]
    by_cases hz : p.val.2.2.1=0
    · simp [hz]
    · constructor <;> field_simp [ht',hz,Complex.I_ne_zero] <;>
        ring_nf <;> simp [Complex.I_sq] <;> ring

theorem actualWToY (p : AllCharts) (hw : finiteGood p) (hy : finiteYGood p) :
    tripleY p=wToY (tripleW p) := by
  obtain ⟨h1,h2⟩ := actual_chart_transition p hw hy
  simp [tripleW,tripleY,wToY,h1,h2]

theorem actualYToW (p : AllCharts) (hw : finiteGood p) (hy : finiteYGood p) :
    tripleW p=yToW (tripleY p) := by
  have hz : affineY p≠0 := by
    unfold affineY
    apply div_ne_zero
    · apply mul_ne_zero
      · split
        · exact one_ne_zero
        · exact pow_ne_zero _ (inv_ne_zero (hw.1.resolve_left ‹_›))
      · exact hy.2
    · exact hw.2
  obtain ⟨h1,h2⟩ := actual_chart_transition p hw hy
  simp [tripleW,tripleY,yToW,h1,h2,div_inv_eq_mul,hz]

#print axioms contDiff_crossW
#print axioms contDiff_crossY
#print axioms actualCrossW
#print axioms actualCrossY
#print axioms actualWToY
#print axioms actualYToW
end ThomasYauTransitions

namespace ThomasYauTransitions
open ThomasYauModelLocal
theorem wChart_on_rep (p : PreimageGood) :
    (actualWZeroHomeo (restrictQuot p)).val=tripleW p.val := by
  change ((descendedCoords (restrictQuot p)).1,(descendedCoords (restrictQuot p)).2.1,
    (descendedCoords (restrictQuot p)).2.2.1)=_
  rw [descended_compute]
  rfl

theorem yChart_on_rep (p : YPreimage) :
    (actualYZeroHomeo (yRestrictQuot p)).val=tripleY p.val := by
  change ((yDescended (yRestrictQuot p)).1,(yDescended (yRestrictQuot p)).2.1,
    (yDescended (yRestrictQuot p)).2.2.1)=_
  rw [yDescended_compute]
  rfl

theorem actual_quotient_W_Y (m : Model) (hw : m∈finiteAffineDomain) (hy : m∈finiteYDomain) :
    (actualYZeroHomeo ⟨m,hy⟩).val = wToY (actualWZeroHomeo ⟨m,hw⟩).val := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have hpw : p∈PreimageGood := hw
  have hpy : p∈YPreimage := hy
  have h1 := wChart_on_rep ⟨p,hpw⟩
  have h2 := yChart_on_rep ⟨p,hpy⟩
  -- The restricted quotient map is the literal original quotient map.
  change (actualWZeroHomeo ⟨Quot.mk glue p,hw⟩).val=tripleW p at h1
  change (actualYZeroHomeo ⟨Quot.mk glue p,hy⟩).val=tripleY p at h2
  rw [h1,h2]
  exact actualWToY p (preimage_good ⟨p,hpw⟩) (yPreimage_good ⟨p,hpy⟩)

theorem actual_quotient_W_infinity (m : Model) (hw : m∈finiteAffineDomain)
    (hi : m∈infinityAffineDomain) :
    (actualInfinityWZeroHomeo ⟨m,hi⟩).val = crossW (actualWZeroHomeo ⟨m,hw⟩).val := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have hpw : p∈PreimageGood := hw
  have hpi : swapRepE false p ∈ PreimageGood := hi
  have h1 := wChart_on_rep ⟨p,hpw⟩
  have h2 := wChart_on_rep ⟨swapRepE false p,hpi⟩
  change (actualWZeroHomeo ⟨Quot.mk glue p,hw⟩).val=tripleW p at h1
  change (actualInfinityWZeroHomeo ⟨Quot.mk glue p,hi⟩).val=tripleW (swapRepE false p) at h2
  have hb : base p≠0 := by
    intro hz
    have hp := (preimage_good ⟨p,hpw⟩).1.resolve_right (not_not_intro hz)
    have hq := (preimage_good ⟨swapRepE false p,hpi⟩).1.resolve_right (by simp [hz])
    simp [hp] at hq
  rw [h1,h2]
  exact actualCrossW p hb

theorem actual_quotient_Y_infinity (m : Model) (hy : m∈finiteYDomain)
    (hi : m∈infinityYDomain) :
    (actualInfinityYZeroHomeo ⟨m,hi⟩).val = crossY (actualYZeroHomeo ⟨m,hy⟩).val := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have hpw : p∈YPreimage := hy
  have hpi : swapRepE false p ∈ YPreimage := hi
  have h1 := yChart_on_rep ⟨p,hpw⟩
  have h2 := yChart_on_rep ⟨swapRepE false p,hpi⟩
  change (actualYZeroHomeo ⟨Quot.mk glue p,hy⟩).val=tripleY p at h1
  change (actualInfinityYZeroHomeo ⟨Quot.mk glue p,hi⟩).val=tripleY (swapRepE false p) at h2
  have hb : base p≠0 := by
    intro hz
    have hp := (yPreimage_good ⟨p,hpw⟩).1.resolve_right (not_not_intro hz)
    have hq := (yPreimage_good ⟨swapRepE false p,hpi⟩).1.resolve_right (by simp [hz])
    simp [hp] at hq
  rw [h1,h2]
  exact actualCrossY p hb

#print axioms actual_quotient_W_Y
#print axioms actual_quotient_W_infinity
#print axioms actual_quotient_Y_infinity
end ThomasYauTransitions

namespace ThomasYauTransitions
open ThomasYauModelLocal
def crossWInv (q : E) : E := (q.1⁻¹,-q.1⁻¹^4*q.2.1,-Complex.I*q.1⁻¹^6*q.2.2)
def crossYInv (q : E) : E := (q.1⁻¹,-Complex.I*q.1^2*q.2.1,Complex.I*q.1^6*q.2.2)
theorem contDiff_crossWInv : ContDiffOn ℂ ⊤ crossWInv tNonzero := by
  have ht : ContDiff ℂ ⊤ (@Prod.fst ℂ (ℂ × ℂ)) := contDiff_fst
  have hx : ContDiff ℂ ⊤ (fun p : E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℂ ⊤ (fun p : E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hi : ContDiffOn ℂ ⊤ (fun p : E => p.1⁻¹) tNonzero :=
    ht.contDiffOn.inv (fun p hp => hp)
  exact hi.prodMk (((hi.pow 4).neg.mul hx.contDiffOn).prodMk
    ((contDiff_const.contDiffOn.mul (hi.pow 6)).mul hy.contDiffOn))
theorem contDiff_crossYInv : ContDiffOn ℂ ⊤ crossYInv tNonzero := by
  have ht : ContDiff ℂ ⊤ (@Prod.fst ℂ (ℂ × ℂ)) := contDiff_fst
  have hx : ContDiff ℂ ⊤ (fun p : E => p.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℂ ⊤ (fun p : E => p.2.2) := contDiff_snd.comp contDiff_snd
  have hi : ContDiffOn ℂ ⊤ (fun p : E => p.1⁻¹) tNonzero :=
    ht.contDiffOn.inv (fun p hp => hp)
  exact hi.prodMk (((contDiff_const.mul (ht.pow 2)).mul hx).contDiffOn.prodMk
    (((contDiff_const.mul (ht.pow 6)).mul hy).contDiffOn))

theorem crossW_inverse (q : E) (hq : q.1≠0) : crossWInv (crossW q)=q := by
  rcases q with ⟨t,x,y⟩
  simp [crossWInv,crossW]
  constructor <;> field_simp [hq] <;> ring_nf <;> simp [Complex.I_sq]

theorem crossY_inverse (q : E) (hq : q.1≠0) : crossYInv (crossY q)=q := by
  rcases q with ⟨t,z,w⟩
  simp [crossYInv,crossY]
  constructor <;> field_simp [hq] <;> ring_nf <;> simp [Complex.I_sq]

theorem actual_quotient_infinity_W_Y (m : Model) (hw : m∈infinityAffineDomain)
    (hy : m∈infinityYDomain) :
    (actualInfinityYZeroHomeo ⟨m,hy⟩).val = wToY (actualInfinityWZeroHomeo ⟨m,hw⟩).val :=
  actual_quotient_W_Y (swapHomeo m) hw hy

#print axioms contDiff_crossWInv
#print axioms contDiff_crossYInv
#print axioms crossW_inverse
#print axioms crossY_inverse
#print axioms actual_quotient_infinity_W_Y
end ThomasYauTransitions
