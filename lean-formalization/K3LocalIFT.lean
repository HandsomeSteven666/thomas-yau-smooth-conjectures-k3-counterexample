import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic

noncomputable section
open Set Filter ContinuousLinearMap
namespace ThomasYauK3IFT
abbrev E := ℂ × ℂ × ℂ
def T : E →L[ℂ] ℂ := ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)
def X : E →L[ℂ] ℂ := (ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
def Y : E →L[ℂ] ℂ := (ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.snd ℂ ℂ (ℂ × ℂ))
def fW (p : E) : ℂ := p.2.2^2-p.2.1^3-(p.1^12-1)
def fY (p : E) : ℂ := p.2.2-p.2.1^3-(p.1^12-1)*p.2.2^3
def dW (p : E) : E →L[ℂ] ℂ := (2*p.2.2) • Y - (3*p.2.1^2) • X - (12*p.1^11) • T
def dY (p : E) : E →L[ℂ] ℂ := (1-3*(p.1^12-1)*p.2.2^2) • Y - (3*p.2.1^2) • X -
    (12*p.1^11*p.2.2^3) • T

theorem derivativeW (p : E) : HasFDerivAt fW (dW p) p := by
  have ht := T.hasFDerivAt (x:=p)
  have hx := X.hasFDerivAt (x:=p)
  have hy := Y.hasFDerivAt (x:=p)
  have hT := (hasDerivAt_pow 12 (T p)).hasFDerivAt.comp p ht
  have hX := (hasDerivAt_pow 3 (X p)).hasFDerivAt.comp p hx
  have hY := (hasDerivAt_pow 2 (Y p)).hasFDerivAt.comp p hy
  have h := (hY.sub hX).sub (hT.sub_const 1)
  have he : dW p =
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (2*Y p^(2-1))).comp Y) -
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (3*X p^(3-1))).comp X) -
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (12*T p^(12-1))).comp T) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [dW,T,X,Y]
    ring
  rw [he]
  exact h

theorem derivativeY (p : E) : HasFDerivAt fY (dY p) p := by
  have ht := T.hasFDerivAt (x:=p)
  have hx := X.hasFDerivAt (x:=p)
  have hy := Y.hasFDerivAt (x:=p)
  have hT := (hasDerivAt_pow 12 (T p)).hasFDerivAt.comp p ht
  have hX := (hasDerivAt_pow 3 (X p)).hasFDerivAt.comp p hx
  have hY := (hasDerivAt_pow 3 (Y p)).hasFDerivAt.comp p hy
  have h := (hy.sub hX).sub ((hT.sub_const 1).mul hY)
  have he : dY p = Y - ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (3*X p^(3-1))).comp X) -
    ((T p^12-1) • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (3*Y p^(3-1))).comp Y) +
    (Y p^3) • ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (12*T p^(12-1))).comp T)) := by
    apply ContinuousLinearMap.ext
    intro v
    simp [dY,T,X,Y]
    ring
  rw [he]
  exact h

theorem W_regular (p : E) (hp : fW p=0) :
    LinearMap.range (dW p).toLinearMap=⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro z
  by_cases hy : p.2.2≠0
  · refine ⟨(0,0,z/(2*p.2.2)),?_⟩
    simp [dW,T,X,Y]
    field_simp
  · by_cases hx : p.2.1≠0
    · refine ⟨(0,-z/(3*p.2.1^2),0),?_⟩
      simp [dW,T,X,Y]
      field_simp
    · push_neg at hy hx
      have ht : p.1≠0 := by intro he; simp [fW,he,hx,hy] at hp
      refine ⟨(-z/(12*p.1^11),0,0),?_⟩
      simp [dW,T,X,Y]
      field_simp

theorem Y_regular (p : E) (hp : fY p=0) :
    LinearMap.range (dY p).toLinearMap=⊤ := by
  apply LinearMap.range_eq_top.mpr
  intro z
  by_cases hw : 1-3*(p.1^12-1)*p.2.2^2≠0
  · refine ⟨(0,0,z/(1-3*(p.1^12-1)*p.2.2^2)),?_⟩
    simp [dY,T,X,Y]
    field_simp
  · have hx : p.2.1≠0 := by
      intro hz
      have hy : p.2.2≠0 := by intro he; simp [he] at hw
      have he : (p.1^12-1)*p.2.2^2=1 := by
        have h : p.2.2*((p.1^12-1)*p.2.2^2-1)=0 := by
          unfold fY at hp
          rw [hz] at hp
          linear_combination -hp
        exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hy)
      have hwz : 1-3*(p.1^12-1)*p.2.2^2=0 := not_not.mp hw
      have hbad : (1:ℂ)-3=0 := by
        rw [mul_assoc,he,mul_one] at hwz
        exact hwz
      norm_num at hbad
    refine ⟨(0,-z/(3*p.2.1^2),0),?_⟩
    simp [dY,T,X,Y]
    field_simp

theorem W_strict (p : E) : HasStrictFDerivAt fW (dW p) p := by
  have h : ContDiff ℂ 1 fW := by unfold fW; fun_prop
  exact h.contDiffAt.hasStrictFDerivAt' (derivativeW p) (by simp)
theorem Y_strict (p : E) : HasStrictFDerivAt fY (dY p) p := by
  have h : ContDiff ℂ 1 fY := by unfold fY; fun_prop
  exact h.contDiffAt.hasStrictFDerivAt' (derivativeY p) (by simp)

theorem W_local_chart (p : E) (hp : fW p=0) :
    ∃ e : PartialHomeomorph E (ℂ × LinearMap.ker (dW p).toLinearMap),
      p ∈ e.source ∧ e p=(0,0) ∧ ∀ q, (e q).1=fW q := by
  have hd := W_strict p
  have hr := W_regular p hp
  refine ⟨hd.implicitToPartialHomeomorph _ _ hr,hd.mem_implicitToPartialHomeomorph_source hr,?_,?_⟩
  · rw [hd.implicitToPartialHomeomorph_self hr,hp]
  · intro q; exact hd.implicitToPartialHomeomorph_fst hr q

theorem Y_local_chart (p : E) (hp : fY p=0) :
    ∃ e : PartialHomeomorph E (ℂ × LinearMap.ker (dY p).toLinearMap),
      p ∈ e.source ∧ e p=(0,0) ∧ ∀ q, (e q).1=fY q := by
  have hd := Y_strict p
  have hr := Y_regular p hp
  refine ⟨hd.implicitToPartialHomeomorph _ _ hr,hd.mem_implicitToPartialHomeomorph_source hr,?_,?_⟩
  · rw [hd.implicitToPartialHomeomorph_self hr,hp]
  · intro q; exact hd.implicitToPartialHomeomorph_fst hr q

#print axioms W_regular
#print axioms Y_regular
#print axioms W_local_chart
#print axioms Y_local_chart
end ThomasYauK3IFT

namespace ThomasYauK3IFT
open Set
theorem ker_dim_two (d : E →L[ℂ] ℂ) (hr : LinearMap.range d.toLinearMap=⊤) :
    Module.finrank ℂ (LinearMap.ker d.toLinearMap)=2 := by
  have h := d.toLinearMap.finrank_range_add_finrank_ker
  rw [hr,finrank_top,Module.finrank_self] at h
  have hE : Module.finrank ℂ E=3 := by simp [E,Module.finrank_prod]
  rw [hE] at h
  omega

def kerEquiv (d : E →L[ℂ] ℂ) (hr : LinearMap.range d.toLinearMap=⊤) :
    LinearMap.ker d.toLinearMap ≃L[ℂ] (ℂ × ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by rw [ker_dim_two d hr]; simp [Module.finrank_prod])

-- Restrict the actual ambient implicit chart to its zero slice.
def sliceHomeo {K : Type*} [TopologicalSpace K] (f : E → ℂ)
    (e : PartialHomeomorph E (ℂ × K)) (he : ∀ q, (e q).1=f q) :
    {q : E // q∈e.source ∧ f q=0} ≃ₜ {k : K // ((0:ℂ),k)∈e.target} where
  toFun q := ⟨(e q.val).2,by
    have hz : (e q.val).1=0 := (he _).trans q.property.2
    have hm := e.map_source q.property.1
    simpa [← hz] using hm⟩
  invFun k := ⟨e.symm (0,k.val), e.map_target k.property, by
    rw [← he,e.right_inv k.property]⟩
  left_inv q := by
    apply Subtype.ext
    have hz : (e q.val).1=0 := (he _).trans q.property.2
    have hh : ((0:ℂ),(e q.val).2)=e q.val := Prod.ext hz.symm rfl
    change e.symm ((0:ℂ),(e q.val).2)=q.val
    rw [hh,e.left_inv q.property.1]
  right_inv k := by
    apply Subtype.ext
    change (e (e.symm ((0:ℂ),k.val))).2=k.val
    rw [e.right_inv k.property]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_snd.comp (e.continuousOn.comp_continuous continuous_subtype_val (fun q => q.property.1))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact e.symm.continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val) (fun k => k.property)

theorem slice_target_open {K : Type*} [TopologicalSpace K] (e : PartialHomeomorph E (ℂ × K)) :
    IsOpen {k : K | ((0:ℂ),k)∈e.target} :=
  e.open_target.preimage (continuous_const.prodMk continuous_id)

theorem W_surface_model (p : E) (hp : fW p=0) :
    ∃ (S : Set E) (V : Set (LinearMap.ker (dW p).toLinearMap)),
      IsOpen S ∧ p∈S ∧ IsOpen V ∧ (0:LinearMap.ker (dW p).toLinearMap)∈V ∧
      Nonempty ({q : E // q∈S ∧ fW q=0} ≃ₜ V) := by
  obtain ⟨e,hs,h0,he⟩ := W_local_chart p hp
  refine ⟨e.source,{k | ((0:ℂ),k)∈e.target},e.open_source,hs,slice_target_open e,?_,⟨sliceHomeo fW e he⟩⟩
  have h := e.map_source hs
  simpa [h0] using h

theorem Y_surface_model (p : E) (hp : fY p=0) :
    ∃ (S : Set E) (V : Set (LinearMap.ker (dY p).toLinearMap)),
      IsOpen S ∧ p∈S ∧ IsOpen V ∧ (0:LinearMap.ker (dY p).toLinearMap)∈V ∧
      Nonempty ({q : E // q∈S ∧ fY q=0} ≃ₜ V) := by
  obtain ⟨e,hs,h0,he⟩ := Y_local_chart p hp
  refine ⟨e.source,{k | ((0:ℂ),k)∈e.target},e.open_source,hs,slice_target_open e,?_,⟨sliceHomeo fY e he⟩⟩
  have h := e.map_source hs
  simpa [h0] using h

#print axioms ker_dim_two
#print axioms kerEquiv
#print axioms W_surface_model
#print axioms Y_surface_model
end ThomasYauK3IFT
