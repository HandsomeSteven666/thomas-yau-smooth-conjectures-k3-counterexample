import K3CuspOnePoint
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Set Filter Topology
open ThomasYauCompact ThomasYauCuspFiber
namespace ThomasYauK3Projection

def invBase (s : ℂ) : OnePoint ℂ := if s=0 then OnePoint.infty else (s⁻¹ : ℂ)

theorem invBase_cont : Continuous invBase := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z=0
  · subst z
    have hne : Tendsto invBase (𝓝[≠] (0:ℂ)) (𝓝 (OnePoint.infty : OnePoint ℂ)) := by
      have h : Tendsto (fun s : ℂ => (s⁻¹ : ℂ)) (𝓝[≠] (0:ℂ)) (coclosedCompact ℂ) := by
        rw [coclosedCompact_eq_cocompact,← Metric.cobounded_eq_cocompact]
        exact Filter.tendsto_inv₀_nhdsWithin_ne_zero (α:=ℂ)
      apply (OnePoint.tendsto_coe_infty.comp h).congr'
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hn : s≠0 := hs
      simp [invBase,hn]
    change Tendsto invBase (𝓝 (0:ℂ)) (𝓝 (invBase 0))
    rw [← nhdsNE_sup_pure]
    simp only [invBase,if_true] at *
    rw [Filter.tendsto_def] at *
    intro s hs
    refine ⟨hne s hs,?_⟩
    simpa [invBase] using mem_of_mem_nhds hs
  · have h : ContinuousAt (fun s : ℂ => ((s⁻¹ : ℂ) : OnePoint ℂ)) z :=
      OnePoint.continuous_coe.continuousAt.comp (continuousAt_inv₀ hz)
    apply h.congr
    filter_upwards [(isOpen_ne.mem_nhds hz)] with x hx
    simp [invBase,hx]

def baseRep : AllCharts → OnePoint ℂ
  | Sum.inl p => p.val.1
  | Sum.inr p => invBase p.val.1

theorem baseRep_cont : Continuous baseRep := by
  apply continuous_sum_dom.mpr
  exact ⟨OnePoint.continuous_coe.comp (continuous_fst.comp continuous_subtype_val),
    invBase_cont.comp (continuous_fst.comp continuous_subtype_val)⟩

theorem baseRep_glue {p q : AllCharts} (h : glue p q) : baseRep p=baseRep q := by
  rcases h with ⟨hs,hb,_,_,_⟩|⟨hp,hq,hn,hb,_,_,_⟩
  · cases p <;> cases q <;> simp_all [side,base,baseRep]
  · have h0 : base p≠0 := by intro hh; rw [hh,norm_zero] at hn; norm_num at hn
    cases p <;> cases q <;> simp_all [side,base,baseRep,invBase]

def projection : Model → OnePoint ℂ := Quot.lift baseRep (fun _ _ => baseRep_glue)
theorem projection_cont : Continuous projection :=
  (isQuotientMap_quot_mk (r:=glue)).continuous_iff.mpr baseRep_cont

theorem projection_compute (p : AllCharts) : projection (Quot.mk glue p)=baseRep p := rfl

def sectionRep (side : Bool) (s : ℂ) (hs : ‖s‖≤1) : Chart side :=
  ⟨(s,0,1,0),by simp [chartSet,eqn,Prod.norm_def,hs]⟩
theorem projection_surj : Function.Surjective projection := by
  intro z
  induction z using OnePoint.rec with
  | infty =>
    refine ⟨Quot.mk glue (Sum.inr (sectionRep true 0 (by norm_num))),?_⟩
    simp [projection_compute,baseRep,sectionRep,invBase]
  | coe t =>
    by_cases ht : ‖t‖≤1
    · exact ⟨Quot.mk glue (Sum.inl (sectionRep false t ht)),rfl⟩
    · have hz : t≠0 := by intro he; simp [he] at ht
      have hi : ‖t⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge ht))
      refine ⟨Quot.mk glue (Sum.inr (sectionRep true t⁻¹ hi)),?_⟩
      simp [projection_compute,baseRep,sectionRep,invBase,hz]

theorem actual_fibre (t : ℂ) : projection ⁻¹' {(t : OnePoint ℂ)}=actualCuspFiber t := by
  ext m
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  constructor
  · intro h
    have hb : baseRep p=(t : OnePoint ℂ) := h
    refine ⟨p,rfl,?_,?_⟩
    · cases p with
      | inl p => exact Or.inl rfl
      | inr p =>
        refine Or.inr ?_
        intro hz
        change p.val.1=0 at hz
        simp [baseRep,base,invBase,hz] at hb
    · cases p with
      | inl p => simpa [baseRep,affineT,side,base] using hb
      | inr p =>
        by_cases hz : p.val.1=0
        · simp [baseRep,base,invBase,hz] at hb
        · simpa [baseRep,base,side,invBase,affineT,hz] using hb
  · rintro ⟨q,he,hb,ht⟩
    change projection (Quot.mk glue p)=(t : OnePoint ℂ)
    rw [← he,projection_compute]
    cases q with
    | inl q => simpa [baseRep,affineT,side,base] using ht
    | inr q =>
      have hn : q.val.1≠0 := by simpa [finiteBaseGood,side,base] using hb
      simpa [baseRep,base,side,invBase,affineT,hn] using ht

#print axioms invBase_cont
#print axioms projection_cont
#print axioms projection_surj
#print axioms actual_fibre
end ThomasYauK3Projection

namespace ThomasYauK3Projection
open ThomasYauModelLocal ThomasYauTransitions
open Set Topology

theorem projection_finite_good (p : AllCharts) (h : finiteBaseGood p) :
    baseRep p=(affineT p : OnePoint ℂ) := by
  cases p with
  | inl p => rfl
  | inr p =>
    have h0 : p.val.1≠0 := by simpa [finiteBaseGood,side,base] using h
    simp [baseRep,invBase,affineT,side,base,h0]

theorem projection_W_chart (m : finiteAffineDomain) :
    projection m.val=((actualWZeroHomeo m).val.1 : OnePoint ℂ) := by
  obtain ⟨p,hp,he⟩ := m.property
  have hp' : p∈PreimageGood := by
    change Quot.mk glue p∈finiteAffineDomain
    rw [he]; exact m.property
  have h1 : (restrictQuot ⟨p,hp'⟩ : finiteAffineDomain)=m := Subtype.ext he
  have h2 := wChart_on_rep ⟨p,hp'⟩
  rw [h1] at h2
  rw [← he,projection_compute,h2]
  exact projection_finite_good p hp.1

theorem projection_Y_chart (m : finiteYDomain) :
    projection m.val=((actualYZeroHomeo m).val.1 : OnePoint ℂ) := by
  obtain ⟨p,hp,he⟩ := m.property
  have hp' : p∈YPreimage := by
    change Quot.mk glue p∈finiteYDomain
    rw [he]; exact m.property
  have h1 : (yRestrictQuot ⟨p,hp'⟩ : finiteYDomain)=m := Subtype.ext he
  have h2 := yChart_on_rep ⟨p,hp'⟩
  rw [h1] at h2
  rw [← he,projection_compute,h2]
  exact projection_finite_good p hp.1

def baseSwitch (z : OnePoint ℂ) : OnePoint ℂ := z.elim (0:ℂ) invBase
theorem baseSwitch_involutive (z : OnePoint ℂ) : baseSwitch (baseSwitch z)=z := by
  induction z using OnePoint.rec with
  | infty => simp [baseSwitch,invBase]
  | coe t =>
    by_cases h : t=0
    · simp [baseSwitch,invBase,h]
    · simp [baseSwitch,invBase,h]

theorem projection_swapped (m : Model) :
    projection (swapHomeo m)=baseSwitch (projection m) := by
  refine Quot.inductionOn m ?_
  intro p
  change baseRep (swapRepE false p)=baseSwitch (baseRep p)
  cases p with
  | inl p => rfl
  | inr p =>
    by_cases hp : p.val.1=0
    · simp [baseRep,baseSwitch,swapRepE,swapChartE,invBase,hp]
    · simp [baseRep,baseSwitch,swapRepE,swapChartE,invBase,hp]

theorem projection_infinity_W_chart (m : infinityAffineDomain) :
    projection m.val=invBase (actualInfinityWZeroHomeo m).val.1 := by
  have hm := projection_W_chart (⟨swapHomeo m.val,m.property⟩ : finiteAffineDomain)
  change projection (swapHomeo m.val)=((actualInfinityWZeroHomeo m).val.1 : OnePoint ℂ) at hm
  have h := congrArg baseSwitch hm
  rw [projection_swapped,baseSwitch_involutive] at h
  exact h

theorem projection_infinity_Y_chart (m : infinityYDomain) :
    projection m.val=invBase (actualInfinityYZeroHomeo m).val.1 := by
  have hm := projection_Y_chart (⟨swapHomeo m.val,m.property⟩ : finiteYDomain)
  change projection (swapHomeo m.val)=((actualInfinityYZeroHomeo m).val.1 : OnePoint ℂ) at hm
  have h := congrArg baseSwitch hm
  rw [projection_swapped,baseSwitch_involutive] at h
  exact h

#print axioms projection_W_chart
#print axioms projection_Y_chart
#print axioms projection_infinity_W_chart
#print axioms projection_infinity_Y_chart
end ThomasYauK3Projection
