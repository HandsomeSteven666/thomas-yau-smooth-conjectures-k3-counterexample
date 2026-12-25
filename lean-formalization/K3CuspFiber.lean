import K3Transitions
import K3CuspRemovable

noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
namespace ThomasYauCuspFiber

local instance : T2Space Model := actualModel_hausdorff
def yFiberAt (t : ℂ) : Set finiteYDomain := {m | (yDescended m).1=t}
def yEquationFiberAt (t : ℂ) : Set ZeroY := {q | q.val.1=t}

def actualYFiberHomeo (t : ℂ) : yFiberAt t ≃ₜ yEquationFiberAt t :=
  actualYZeroHomeo.subtype (fun _ => Iff.rfl)

def normalizedCuspYHomeo (t : ℂ) (ht : t^12=1) : yEquationFiberAt t ≃ₜ ℂ where
  toFun p := p.val.val.2.1
  invFun z := ⟨⟨(t,z,z^3),by simp [fY,ht]⟩,rfl⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    have h1 : p.val.val.1=t := p.property
    have h2 := p.val.property
    change fY p.val.val=0 at h2
    unfold fY at h2
    rw [h1,ht,sub_self,zero_mul,sub_zero] at h2
    exact Prod.ext h1.symm (Prod.ext rfl (sub_eq_zero.mp h2).symm)
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by apply Continuous.subtype_mk; apply Continuous.subtype_mk; fun_prop

def cuspSmoothLocusHomeo (t : ℂ) (ht : t^12=1) :
    yFiberAt t ≃ₜ ℂ := (actualYFiberHomeo t).trans (normalizedCuspYHomeo t ht)

-- The actual singular fibre is the quotient of homogeneous representatives with
-- finite base coordinate t. Y=0 is precisely the normalized cusp point.
def finiteBaseGood (p : AllCharts) : Prop := side p=false ∨ base p≠0
def cuspPointSet (t : ℂ) : Set Model :=
  {m | ∃ p : AllCharts, (Quot.mk glue p : Model)=m ∧ finiteBaseGood p ∧
      affineT p=t ∧ (fiber p).1=0 ∧ (fiber p).2.1=0}

theorem actual_cusp_Yzero (t : ℂ) (ht : t^12=1) (p : AllCharts)
    (hb : finiteBaseGood p) (hbase : affineT p=t) (hy : (fiber p).2.1=0) :
    (fiber p).1=0 ∧ (fiber p).2.2≠0 := by
  have hp : eqn (b (side p) (base p)) (fiber p)=0 := by
    cases p with | inl p => exact p.property.2.2 | inr p => exact p.property.2.2
  have hz : b (side p) (base p)=0 := by
    by_cases hs : side p=false
    · have h : base p=t := by simpa [affineT,hs] using hbase
      simp [hs,b,h,ht]
    · have hs' : side p=true := by cases h : side p <;> simp_all
      have h0 := hb.resolve_left hs
      have h : (base p)⁻¹=t := by simpa [affineT,hs] using hbase
      have hp : ((base p)⁻¹)^12=1 := by rw [h,ht]
      have hp' : (base p)^12=1 := by
        rw [inv_pow,inv_eq_one] at hp
        exact hp
      simp [hs',b,hp']
  have he : (fiber p).1^3=0 := by simpa [eqn,hy,hz] using hp
  exact ⟨pow_eq_zero he,(allFiber_W_or_Y p).resolve_right (not_not_intro hy)⟩

theorem cusp_coordinate (t : ℂ) (p : AllCharts) (hb : finiteBaseGood p)
    (hbase : affineT p=t) (hx : (fiber p).1=0) (hy : (fiber p).2.1=0) :
    ∃ hp : p∈PreimageGood, descendedCoords (restrictQuot ⟨p,hp⟩)=(t,0,0,0) := by
  have hw := (allFiber_W_or_Y p).resolve_right (not_not_intro hy)
  have hp : p∈PreimageGood := by
    change p∈(Quot.mk glue) ⁻¹' finiteAffineDomain
    rw [good_preimage]
    exact ⟨hb,hw⟩
  refine ⟨hp,?_⟩
  rw [descended_compute]
  simp [affineCoords,hbase,affineX,affineY,hx,hy]

theorem cuspPointSet_subsingleton (t : ℂ) : (cuspPointSet t).Subsingleton := by
  rintro m ⟨p,rfl,hp,htp,hxp,hyp⟩ n ⟨q,rfl,hq,htq,hxq,hyq⟩
  obtain ⟨hp',he⟩ := cusp_coordinate t p hp htp hxp hyp
  obtain ⟨hq',he'⟩ := cusp_coordinate t q hq htq hxq hyq
  have h := descended_injective (he.trans he'.symm)
  exact congrArg Subtype.val h

theorem no_compact_open_map_C {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (f : A→ℂ) (hc : Continuous f) (ho : IsOpenMap f) : False := by
  have hk : IsCompact (Set.range f) := isCompact_range hc
  have hp : IsOpen (Set.range f) := ho.isOpen_range
  have hu := (IsClopen.eq_univ ⟨hk.isClosed,hp⟩ (Set.range_nonempty f))
  have h : IsCompact (Set.univ : Set ℂ) := hu ▸ hk
  letI : CompactSpace ℂ := ⟨h⟩
  exact (not_compactSpace_iff.mpr (inferInstance : NoncompactSpace ℂ)) (inferInstance : CompactSpace ℂ)

theorem no_compact_open_map_smooth_cusp {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (t : ℂ) (ht : t^12=1) (f : A→yFiberAt t)
    (hc : Continuous f) (ho : IsOpenMap f) : False :=
  no_compact_open_map_C ((cuspSmoothLocusHomeo t ht) ∘ f)
    ((cuspSmoothLocusHomeo t ht).continuous.comp hc)
    ((cuspSmoothLocusHomeo t ht).isOpenMap.comp ho)

#print axioms cuspSmoothLocusHomeo
#print axioms actual_cusp_Yzero
#print axioms cuspPointSet_subsingleton
#print axioms no_compact_open_map_smooth_cusp
end ThomasYauCuspFiber

namespace ThomasYauCuspFiber
open Set Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
local instance : T2Space Model := actualModel_hausdorff

def actualCuspFiber (t : ℂ) : Set Model :=
  {m | ∃ p : AllCharts, (Quot.mk glue p : Model)=m ∧ finiteBaseGood p ∧ affineT p=t}

theorem cusp_decomposes (t : ℂ) (ht : t^12=1) :
    actualCuspFiber t = cuspPointSet t ∪ (Subtype.val '' yFiberAt t) := by
  ext m
  constructor
  · rintro ⟨p,rfl,hb,htp⟩
    by_cases hy : (fiber p).2.1=0
    · exact Or.inl ⟨p,rfl,hb,htp,(actual_cusp_Yzero t ht p hb htp hy).1,hy⟩
    · have hp : p∈YPreimage := by
        change p∈(Quot.mk glue) ⁻¹' finiteYDomain
        rw [yGood_preimage]
        exact ⟨hb,hy⟩
      refine Or.inr ⟨yRestrictQuot ⟨p,hp⟩,?_,rfl⟩
      change (yDescended (yRestrictQuot ⟨p,hp⟩)).1=t
      rw [yDescended_compute]
      exact htp
  · rintro (⟨p,rfl,hb,htp,_,_⟩|⟨q,hq,rfl⟩)
    · exact ⟨p,rfl,hb,htp⟩
    · obtain ⟨p,hp,hpq⟩ := q.property
      have hp' : p∈YPreimage := by
        change p∈(Quot.mk glue) ⁻¹' finiteYDomain
        rw [yGood_preimage]
        exact hp
      have he : yRestrictQuot ⟨p,hp'⟩=q := Subtype.ext hpq
      refine ⟨p,hpq,hp.1,?_⟩
      change (yDescended q).1=t at hq
      rw [← he,yDescended_compute] at hq
      exact hq

theorem cusp_exists (t : ℂ) (ht : t^12=1) : (cuspPointSet t).Nonempty := by
  have he : (0:ℂ)^2=0^3+(t^12-1) := by rw [ht]; norm_num
  obtain ⟨p,hp,hc⟩ := affineRepresentative t 0 0 he
  have hx : affineX p=0 := congrArg (fun v : C4 => v.2.1) hc
  have hy : affineY p=0 := congrArg (fun v : C4 => v.2.2.1) hc
  have hbase : affineT p=t := congrArg Prod.fst hc
  have hx' : (fiber p).1=0 := by
    unfold affineX at hx
    have h1 : (if side p=false then (1:ℂ) else (base p)⁻¹^4)≠0 := by
      split
      · exact one_ne_zero
      · exact pow_ne_zero _ (inv_ne_zero (hp.1.resolve_left ‹_›))
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hx).resolve_right hp.2)).resolve_left h1
  have hy' : (fiber p).2.1=0 := by
    unfold affineY at hy
    have h1 : (if side p=false then (1:ℂ) else (base p)⁻¹^6)≠0 := by
      split
      · exact one_ne_zero
      · exact pow_ne_zero _ (inv_ne_zero (hp.1.resolve_left ‹_›))
    exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hy).resolve_right hp.2)).resolve_left h1
  exact ⟨Quot.mk glue p,p,rfl,hp.1,hbase,hx',hy'⟩

theorem cusp_and_smooth_disjoint (t : ℂ) :
    Disjoint (cuspPointSet t) (Subtype.val '' yFiberAt t) := by
  apply Set.disjoint_left.mpr
  rintro m ⟨p,rfl,hb,htp,hx,hy⟩ ⟨q,hq,hqm⟩
  have h' : (Quot.mk glue p : Model) ∈ finiteYDomain := by rw [← hqm]; exact q.property
  change p∈(Quot.mk glue) ⁻¹' finiteYDomain at h'
  rw [yGood_preimage] at h'
  exact h'.2 hy

theorem unique_cusp (t : ℂ) (ht : t^12=1) : ∃! m : Model, m∈cuspPointSet t := by
  obtain ⟨m,hm⟩ := cusp_exists t ht
  exact ⟨m,hm,fun n hn => cuspPointSet_subsingleton t hn hm⟩

#print axioms cusp_decomposes
#print axioms unique_cusp
#print axioms cusp_and_smooth_disjoint
end ThomasYauCuspFiber

namespace ThomasYauCuspFiber
open Set Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
local instance : T2Space Model := actualModel_hausdorff

def cuspSmoothSubset (t : ℂ) : Set Model := Subtype.val '' yFiberAt t
def actualCuspSmoothHomeo (t : ℂ) (ht : t^12=1) : cuspSmoothSubset t ≃ₜ ℂ :=
  (subImageHomeo finiteYDomain (yFiberAt t)).trans (cuspSmoothLocusHomeo t ht)

def representativesAt (t : ℂ) : Set AllCharts :=
  {p | (side p=false ∧ base p=t) ∨ (side p=true ∧ base p*t=1)}

theorem reps_closed (t : ℂ) : IsClosed (representativesAt t) := by
  exact ((isClosed_discrete {false}).preimage cont_side |>.inter
    (isClosed_eq cont_base continuous_const)).union
    (((isClosed_discrete {true}).preimage cont_side).inter
      (isClosed_eq (cont_base.mul continuous_const) continuous_const))

theorem reps_exact (t : ℂ) (ht : t≠0) (p : AllCharts) :
    p∈representativesAt t ↔ finiteBaseGood p ∧ affineT p=t := by
  by_cases hs : side p=false
  · simp [representativesAt,finiteBaseGood,affineT,hs]
  · have hs' : side p=true := by cases h : side p <;> simp_all
    simp [representativesAt,finiteBaseGood,affineT,hs',hs]
    constructor
    · intro h
      have hp : base p≠0 := by intro he; rw [he,zero_mul] at h; norm_num at h
      exact ⟨hp,by
        have he : t=(base p)⁻¹ := by rw [← one_div]; exact (eq_div_iff hp).2 (by rw [mul_comm]; exact h)
        exact he.symm⟩
    · rintro ⟨hp,h⟩
      rw [← h,mul_inv_cancel₀ hp]

theorem actualCuspFiber_compact (t : ℂ) (ht : t^12=1) : IsCompact (actualCuspFiber t) := by
  have ht0 : t≠0 := by intro h; rw [h] at ht; norm_num at ht
  have he : actualCuspFiber t=(Quot.mk glue) '' representativesAt t := by
    ext m
    constructor
    · rintro ⟨p,rfl,hb,hp⟩
      exact ⟨p,(reps_exact t ht0 p).2 ⟨hb,hp⟩,rfl⟩
    · rintro ⟨p,hp,rfl⟩
      exact ⟨p,rfl,(reps_exact t ht0 p).1 hp⟩
  rw [he]
  exact (reps_closed t).isCompact.image (isQuotientMap_quot_mk (r:=glue)).continuous

theorem actualCuspFiber_closed (t : ℂ) (ht : t^12=1) : IsClosed (actualCuspFiber t) :=
  (actualCuspFiber_compact t ht).isClosed

#print axioms actualCuspSmoothHomeo
#print axioms actualCuspFiber_compact
#print axioms actualCuspFiber_closed
end ThomasYauCuspFiber
