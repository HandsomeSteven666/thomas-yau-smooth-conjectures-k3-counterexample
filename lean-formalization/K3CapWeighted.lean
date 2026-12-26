import K3CapCoordinate
open scoped Topology
noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauCuspFiber
open ThomasYauCuspOnePoint ThomasYauTransitions
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def cuspParam (w : ℂ) : P := (w^2,w^3)
theorem cuspParam_defect (w : ℂ) : cuspDefect (cuspParam w)=0 := by simp [cuspDefect,cuspParam]; ring
theorem cuspParam_inj : Function.Injective cuspParam := by
  intro u v h
  have hx : u^2=v^2 := congrArg Prod.fst h
  have hy : u^3=v^3 := congrArg Prod.snd h
  by_cases hu : u=0
  · subst u; simp at hx; exact (pow_eq_zero hx.symm).symm
  have hv : v≠0 := by intro hv; rw [hv,zero_pow (by norm_num : 2≠0)] at hx; exact hu (pow_eq_zero hx)
  have he : u^3/u^2=v^3/v^2 := by rw [hx,hy]
  field_simp [hu,hv] at he
  exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 2 hv)) (by linear_combination he)
theorem cuspParam_surj (p : P) (hp : cuspDefect p=0) : ∃ w, cuspParam w=p := by
  have hEq : p.2^2=p.1^3 := sub_eq_zero.mp hp
  by_cases hx : p.1=0
  · have hy : p.2=0 := by simpa [hx] using hEq
    exact ⟨0,Prod.ext (by simp [cuspParam,hx]) (by simp [cuspParam,hy])⟩
  · obtain ⟨h1,h2⟩ := ThomasYauPrimitive.cusp_param p.1 p.2 hx hEq
    exact ⟨p.2/p.1,Prod.ext h1 h2⟩
theorem weightedMap_cuspParam (q : ℂ→ℂ) (w : ℂ) :
    weightedMap q (cuspParam w)=cuspParam (w*q 0) := by
  simp [weightedMap,cuspParam,show cuspDefect (w^2,w^3)=0 from cuspParam_defect w,mul_pow]
theorem qzero_ne_from_wedge (k : ℂ) (hk : k≠0) (q : ℂ→ℂ)
    (h : ∀ u v : P, wedge (weightedMapD q 0 u) (weightedMapD q 0 v)=residueCoeff k 0*wedge u v) :
    q 0≠0 := by
  intro hq
  have he := h (1,0) (0,1)
  rw [weightedMap_wedge,residueCoeff_at_zero] at he
  simp [cuspDefect,hq,wedge] at he
  exact (div_ne_zero (neg_ne_zero.mpr hk) (by norm_num)) he.symm

theorem actualDarbouxEmbed_on_cuspParam (q : ℂ→ℂ) (hq : q 0≠0)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hmap : (e:P→P)=weightedMap q)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (w : ℂ) (hw : cuspParam w∈e.target) :
    actualDarbouxEmbed e he ⟨cuspParam w,hw⟩=rawCuspModel (w/q 0) := by
  have hsrc := e.map_target hw
  have hd : cuspDefect (e.symm (cuspParam w))=0 :=
    (hdef _ hsrc).mp (by rw [e.right_inv hw,cuspParam_defect])
  obtain ⟨v,hv⟩ := cuspParam_surj _ hd
  have h := e.right_inv hw
  rw [← hv,hmap,weightedMap_cuspParam] at h
  have hvw : v*q 0=w := cuspParam_inj h
  have heq : v=w/q 0 := (eq_div_iff hq).mpr hvw
  unfold actualDarbouxEmbed rawCuspModel
  change (actualWZeroHomeo.symm (cuspGraph (e.symm (cuspParam w)))).val=_
  rw [← hv,heq]
  rfl

#print axioms cuspParam_inj
#print axioms qzero_ne_from_wedge
#print axioms actualDarbouxEmbed_on_cuspParam
end ThomasYauCuspChart
