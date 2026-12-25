import PrimitiveSquare
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
open scoped Topology
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive
theorem complex_comp_real {f : ℂ→ℂ} {u : ℝ→ℂ} {t : ℝ} {d e : ℂ}
    (hf : HasDerivAt f d (u t)) (hu : HasDerivAt u e t) :
    HasDerivAt (fun s => f (u s)) (d*e) t := by
  have h := (hf.complexToReal_fderiv.comp t hu.hasFDerivAt).hasDerivAt
  simpa using h
theorem realPart_deriv {u : ℝ→ℂ} {t : ℝ} {d : ℂ} (h : HasDerivAt u d t) :
    HasDerivAt (fun s => (u s).re) d.re t := by
  have h' := (Complex.reCLM.hasFDerivAt.comp t h.hasFDerivAt).hasDerivAt
  simpa using h'

def rayYPlus (c : ℝ) (i : Fin 3) (t : ℝ) : ℂ :=
  if i=0 then (horizontalF c (-c*t):ℂ)
  else if i=1 then verticalRoot c t else lowerRoot c t
def rayY (c : ℝ) (i : Fin 3) (s : Bool) (t : ℝ) : ℂ :=
  if s then -rayYPlus c i t else rayYPlus c i t
def rayAmbient (c : ℝ) (i : Fin 3) (s : Bool) (t : ℝ) : ℂ × ℂ :=
  ((t:ℂ)*branchVertex c i,rayY c i s t)
theorem rayAmbient_actual (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) (t : unitInterval) :
    rayAmbient c i s t=(graphEdge c hc.le i s t).val := by
  apply Prod.ext
  · exact (graphEdge_proj c hc.le i s t).symm
  · have h : hx c (1-(t:ℝ))= -c*(t:ℝ) := by unfold hx; ring
    cases s <;> unfold rayAmbient rayY rayYPlus graphEdge edgePlus <;>
      split_ifs <;> simp [horizontal,up,conjugate,lowerRoot,h,ThomasYauClosedPaths.flip]
theorem verticalRoot_diff (c t : ℝ) (hc : 0<c) (ht : t∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (verticalRoot c) t := by
  have h0 : 0<c^2+t^2 := by positivity
  have hs : c<Real.sqrt (c^2+t^2) := by
    have hs0 : Real.sqrt (c^2+t^2)^2=c^2+t^2 := Real.sq_sqrt h0.le
    by_contra! h
    have hn := Real.sqrt_nonneg (c^2+t^2)
    nlinarith [sq_pos_of_pos ht.1]
  have hR : 0<(Real.sqrt (c^2+t^2)+c)/2 := by linarith
  have hI : 0<(Real.sqrt (c^2+t^2)-c)/2 := by linarith
  have hT : 0<1-t^2 := by nlinarith [mul_pos ht.1 (sub_pos.mpr ht.2)]
  have hsd : DifferentiableAt ℝ (fun t : ℝ=>Real.sqrt (c^2+t^2)) t :=
    (by fun_prop : DifferentiableAt ℝ (fun t : ℝ=>c^2+t^2) t).sqrt h0.ne'
  have hdR : DifferentiableAt ℝ (rootRe c) t :=
    ((hsd.add_const c).div_const 2).sqrt hR.ne'
  have hdI : DifferentiableAt ℝ (rootIm c) t :=
    ((hsd.sub_const c).div_const 2).sqrt hI.ne'
  have hdT : DifferentiableAt ℝ (fun t : ℝ=>Real.sqrt (1-t^2)) t :=
    (by fun_prop : DifferentiableAt ℝ (fun t : ℝ=>1-t^2) t).sqrt hT.ne'
  unfold verticalRoot upperRoot
  exact ((Complex.ofRealCLM.differentiableAt.comp t hdR).add
    ((Complex.ofRealCLM.differentiableAt.comp t hdI).mul_const Complex.I)).mul
    (Complex.ofRealCLM.differentiableAt.comp t hdT)
theorem rayY_diff (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (rayY c i s) t := by
  have hp : DifferentiableAt ℝ (rayYPlus c i) t := by
    unfold rayYPlus
    split_ifs with hi hj
    · have h : 0<(-c*t+c)*(1+(-c*t)^2) := by
        apply mul_pos
        · nlinarith [mul_pos hc (sub_pos.mpr ht.2)]
        · positivity
      unfold horizontalF
      exact Complex.ofRealCLM.differentiableAt.comp t ((by fun_prop : DifferentiableAt ℝ (fun x : ℝ=>(-c*x+c)*(1+(-c*x)^2)) t).sqrt h.ne')
    · exact verticalRoot_diff c t hc ht
    · exact Complex.conjCLE.differentiableAt.comp t (verticalRoot_diff c t hc ht)
  cases s
  · exact hp
  · exact hp.neg
theorem rayAmbient_diff (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
    DifferentiableAt ℝ (rayAmbient c i s) t :=
  ((Complex.ofRealCLM.differentiableAt : DifferentiableAt ℝ (fun t : ℝ=>(t:ℂ)) t).mul_const _).prodMk (rayY_diff c hc i s t ht)
theorem rayDensity_real_actual (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) (t : ℝ)
    (ht : t∈Icc (0:ℝ) 1) :
    signedRayDensity c i s t=(rayY c i s t*branchVertex c i).re := by
  let u : unitInterval := ⟨t,ht⟩
  have he := signedRayDensity_actual c hc i s u
  rw [← rayAmbient_actual c hc i s u] at he
  exact he
def rayPath (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) : C(unitInterval,Curve c) :=
  ⟨graphEdge c hc.le i s,graphEdge_cont c hc.le i s⟩
def rayChartFunction {c : ℝ} (C : PrimitiveChart c) (i : Fin 3) (s : Bool) (t : ℝ) : ℝ :=
  (C.F (C.coord (rayAmbient c i s t))).re
theorem rayChart_eq {c : ℝ} (hc : 0<c) (C : PrimitiveChart c) (i : Fin 3) (s : Bool) (t : unitInterval) :
    rayChartFunction C i s t=chartValue C (rayPath c hc i s t) := by
  unfold rayChartFunction chartValue rayPath
  rw [rayAmbient_actual c hc i s t]
  rfl
theorem rayChart_deriv {c : ℝ} (hc : 0<c) (C : PrimitiveChart c) (i : Fin 3) (s : Bool)
    (a b : unitInterval) (hC : rayPath c hc i s '' Icc a b⊆C.source)
    (t : ℝ) (ht : t∈Ioo (a:ℝ) (b:ℝ)) :
    HasDerivAt (rayChartFunction C i s) (signedRayDensity c i s t) t := by
  have ht0 : 0<t := a.property.1.trans_lt ht.1
  have ht1 : t<1 := ht.2.trans_le b.property.2
  let u : unitInterval := ⟨t,ht0.le,ht1.le⟩
  have hu : u∈Icc a b := ⟨ht.1.le,ht.2.le⟩
  let q : Curve c := rayPath c hc i s u
  have hq : q∈C.source := hC ⟨u,hu,rfl⟩
  have hqa : rayAmbient c i s t=q.val := rayAmbient_actual c hc i s u
  let k : ℝ→ℂ := fun z=>C.coord (rayAmbient c i s z)
  have hkc : DifferentiableAt ℝ k t := by
    have hd := (C.coord_diff ⟨q,hq⟩).restrictScalars ℝ
    rw [← hqa] at hd
    exact hd.comp t (rayAmbient_diff c hc i s t ⟨ht0,ht1⟩)
  have hkt : k t∈C.target := by
    change C.coord (rayAmbient c i s t)∈C.target
    rw [hqa]
    exact chartCoord_mem C q hq
  have he : (fun z => C.X (k z)) =ᶠ[𝓝 t] fun z : ℝ=>(z:ℂ)*branchVertex c i := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with z hz
    have hz0 : 0≤z := a.property.1.trans hz.1.le
    have hz1 : z≤1 := hz.2.le.trans b.property.2
    let w : unitInterval := ⟨z,hz0,hz1⟩
    have hw : w∈Icc a b := ⟨hz.1.le,hz.2.le⟩
    have hp : rayPath c hc i s w∈C.source := hC ⟨w,hw,rfl⟩
    have hXY := chartCoord_inv C (rayPath c hc i s w) hp
    change (C.X (C.coord (graphEdge c hc.le i s w).val), C.Y (C.coord (graphEdge c hc.le i s w).val))=(graphEdge c hc.le i s w).val at hXY
    rw [← rayAmbient_actual c hc i s w] at hXY
    exact congrArg Prod.fst hXY
  have hx : HasDerivAt (fun z : ℝ => (z:ℂ)*branchVertex c i) (branchVertex c i) t := by
    simpa using Complex.ofRealCLM.hasDerivAt.mul_const (branchVertex c i)
  have hcomp := complex_comp_real (C.dX _ hkt) hkc.hasDerivAt
  have hdx : C.dx (k t)*deriv k t=branchVertex c i :=
    (hcomp.congr_of_eventuallyEq he.symm).deriv.symm.trans hx.deriv
  have hy : C.Y (k t)=rayY c i s t := by
    have hXY := chartCoord_inv C q hq
    rw [← hqa] at hXY
    exact congrArg Prod.snd hXY
  have hd := realPart_deriv (complex_comp_real (C.primitive _ hkt) hkc.hasDerivAt)
  have hden : (C.Y (k t)*C.dx (k t)*deriv k t).re=signedRayDensity c i s t := by
    rw [mul_assoc,hdx,hy,rayDensity_real_actual c hc i s t ⟨ht0.le,ht1.le⟩]
  rw [hden] at hd
  exact hd
#print axioms rayAmbient_actual
#print axioms rayAmbient_diff
#print axioms rayChart_deriv
end ThomasYauPrimitive
end
