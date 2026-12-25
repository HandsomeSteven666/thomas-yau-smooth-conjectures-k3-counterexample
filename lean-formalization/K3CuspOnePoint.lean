import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import K3CuspFiber
import Mathlib.Topology.Compactification.OnePoint

noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauCuspFiber
namespace ThomasYauCuspOnePoint
local instance : T2Space Model := actualModel_hausdorff

theorem cusp_subset (t : ℂ) : cuspPointSet t ⊆ actualCuspFiber t := by
  rintro m ⟨p,hm,hb,htp,_,_⟩
  exact ⟨p,hm,hb,htp⟩
theorem smooth_subset (t : ℂ) (ht : t^12=1) : cuspSmoothSubset t ⊆ actualCuspFiber t := by
  rw [cusp_decomposes t ht]
  exact subset_union_right

def cuspPoint (t : ℂ) (ht : t^12=1) : actualCuspFiber t :=
  ⟨(cusp_exists t ht).choose,cusp_subset t (cusp_exists t ht).choose_spec⟩
theorem cuspPoint_mem (t : ℂ) (ht : t^12=1) :
    (cuspPoint t ht).val∈cuspPointSet t := (cusp_exists t ht).choose_spec

def smoothEmbedding (t : ℂ) (ht : t^12=1) : ℂ → actualCuspFiber t :=
  Set.inclusion (smooth_subset t ht) ∘ (actualCuspSmoothHomeo t ht).symm
theorem smoothEmbedding_isEmbedding (t : ℂ) (ht : t^12=1) :
    IsEmbedding (smoothEmbedding t ht) :=
  (IsEmbedding.inclusion (smooth_subset t ht)).comp (actualCuspSmoothHomeo t ht).symm.isEmbedding

theorem smoothEmbedding_range (t : ℂ) (ht : t^12=1) :
    Set.range (smoothEmbedding t ht) = {cuspPoint t ht}ᶜ := by
  ext m
  constructor
  · rintro ⟨z,rfl⟩
    have hm : (smoothEmbedding t ht z).val∈cuspSmoothSubset t :=
      ((actualCuspSmoothHomeo t ht).symm z).property
    change smoothEmbedding t ht z ≠ cuspPoint t ht
    intro h
    rw [h] at hm
    exact (Set.disjoint_left.mp (cusp_and_smooth_disjoint t)) (cuspPoint_mem t ht) hm
  · intro hm
    change m≠cuspPoint t ht at hm
    have h : m.val∈cuspPointSet t ∪ (Subtype.val '' yFiberAt t) := (le_of_eq (cusp_decomposes t ht)) m.property
    rcases h with hc|hy
    · exact False.elim (hm (Subtype.ext ((cuspPointSet_subsingleton t) hc (cuspPoint_mem t ht))))
    · let q : cuspSmoothSubset t := ⟨m.val,hy⟩
      refine ⟨actualCuspSmoothHomeo t ht q,?_⟩
      apply Subtype.ext
      change ((actualCuspSmoothHomeo t ht).symm ((actualCuspSmoothHomeo t ht) q)).val=m.val
      rw [Homeomorph.symm_apply_apply]

def actualCuspNormalizationTopology (t : ℂ) (ht : t^12=1) : OnePoint ℂ ≃ₜ actualCuspFiber t := by
  haveI : CompactSpace (actualCuspFiber t) := isCompact_iff_compactSpace.mp (actualCuspFiber_compact t ht)
  exact OnePoint.equivOfIsEmbeddingOfRangeEq (cuspPoint t ht)
    (smoothEmbedding t ht) (smoothEmbedding_isEmbedding t ht) (smoothEmbedding_range t ht)

theorem normalization_at_infty (t : ℂ) (ht : t^12=1) :
    actualCuspNormalizationTopology t ht OnePoint.infty=cuspPoint t ht := rfl
theorem normalization_on_smooth (t : ℂ) (ht : t^12=1) (z : ℂ) :
    actualCuspNormalizationTopology t ht (z : OnePoint ℂ)=smoothEmbedding t ht z := rfl

#print axioms actualCuspNormalizationTopology
#print axioms normalization_at_infty
#print axioms normalization_on_smooth
end ThomasYauCuspOnePoint

namespace ThomasYauCuspOnePoint
open Set Filter Topology
open ThomasYauCompact ThomasYauCuspFiber
theorem strict_local_chart_open {A : Type*} [TopologicalSpace A] (f : A → ℂ)
    (h : ∀ a : A, ∃ (e : PartialHomeomorph A ℂ) (d : ℂ),
      a∈e.source ∧ d≠0 ∧ HasStrictDerivAt (f ∘ e.symm) d (e a)) :
    IsOpenMap f := by
  apply isOpenMap_iff_nhds_le.mpr
  intro a
  obtain ⟨e,d,ha,hd,hf⟩ := h a
  have hm := hf.map_nhds_eq hd
  rw [← Filter.map_map,e.symm_map_nhds_eq ha] at hm
  have he : (f ∘ e.symm) (e a)=f a := by simp [Function.comp_def,e.left_inv ha]
  rw [he] at hm
  exact hm.ge

theorem no_compact_locally_immersive_smooth_cusp {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] (t : ℂ) (ht : t^12=1)
    (f : A → cuspSmoothSubset t) (hc : Continuous f)
    (h : ∀ a : A, ∃ (e : PartialHomeomorph A ℂ) (d : ℂ),
      a∈e.source ∧ d≠0 ∧
      HasStrictDerivAt ((actualCuspSmoothHomeo t ht) ∘ f ∘ e.symm) d (e a)) :
    False := by
  let g : A→ℂ := (actualCuspSmoothHomeo t ht) ∘ f
  have hg : Continuous g := (actualCuspSmoothHomeo t ht).continuous.comp hc
  have hopen : IsOpenMap g := strict_local_chart_open g h
  exact no_compact_open_map_C g hg hopen

-- A locally immersive smooth-locus map from a compact domain cannot avoid the
-- actual cusp.  The cusp-branch nonimmersion is proved separately in R43.
theorem compact_map_must_hit_cusp {A : Type*} [TopologicalSpace A]
    [CompactSpace A] [Nonempty A] (t : ℂ) (ht : t^12=1)
    (f : A → actualCuspFiber t) (hc : Continuous f)
    (h : ∀ (g : A → cuspSmoothSubset t),
      (∀ a, (g a).val=(f a).val) →
      ∀ a : A, ∃ (e : PartialHomeomorph A ℂ) (d : ℂ),
        a∈e.source ∧ d≠0 ∧
        HasStrictDerivAt ((actualCuspSmoothHomeo t ht) ∘ g ∘ e.symm) d (e a)) :
    ∃ a, f a=cuspPoint t ht := by
  by_contra! hn
  have hg (a : A) : (f a).val∈cuspSmoothSubset t := by
    have hh : f a ∈ Set.range (smoothEmbedding t ht) := by
      rw [smoothEmbedding_range]
      exact hn a
    obtain ⟨z,hz⟩ := hh
    rw [← hz]
    exact ((actualCuspSmoothHomeo t ht).symm z).property
  let g : A → cuspSmoothSubset t := fun a => ⟨(f a).val,hg a⟩
  have hgc : Continuous g := (continuous_subtype_val.comp hc).subtype_mk hg
  exact no_compact_locally_immersive_smooth_cusp t ht g hgc (h g (fun _ => rfl))

#print axioms strict_local_chart_open
#print axioms no_compact_locally_immersive_smooth_cusp
#print axioms compact_map_must_hit_cusp
end ThomasYauCuspOnePoint

namespace ThomasYauCuspOnePoint
open ThomasYauModelLocal ThomasYauTransitions
open ThomasYauCusp
local instance : T2Space Model := actualModel_hausdorff

def wCoordTotal (m : Model) : (ℂ × ℂ × ℂ) :=
  by
    classical
    exact if h : m∈finiteAffineDomain then (actualWZeroHomeo ⟨m,h⟩).val else 0

theorem wCoordinate_base (t : ℂ) (m : actualCuspFiber t)
    (hw : m.val∈finiteAffineDomain) : (wCoordTotal m.val).1=t := by
  classical
  obtain ⟨p,hp,hb,hbase⟩ := m.property
  have hp' : p∈PreimageGood := by change Quot.mk glue p∈finiteAffineDomain; rw [hp]; exact hw
  have h2 : (⟨m.val,hw⟩ : finiteAffineDomain)=restrictQuot ⟨p,hp'⟩ := Subtype.ext hp.symm
  simp only [wCoordTotal,dif_pos hw,h2,wChart_on_rep,tripleW,hbase]

theorem cuspPoint_W (t : ℂ) (ht : t^12=1) :
    ∃ hw : (cuspPoint t ht).val∈finiteAffineDomain,
      wCoordTotal (cuspPoint t ht).val=(t,0,0) := by
  classical
  obtain ⟨p,hp,hb,hbase,hx,hy⟩ := cuspPoint_mem t ht
  obtain ⟨hp',h⟩ := cusp_coordinate t p hb hbase hx hy
  have hw : (cuspPoint t ht).val∈finiteAffineDomain := by rw [← hp]; exact hp'
  have hm : (⟨(cuspPoint t ht).val,hw⟩ : finiteAffineDomain)=restrictQuot ⟨p,hp'⟩ := Subtype.ext hp.symm
  refine ⟨hw,?_⟩
  simp only [wCoordTotal,dif_pos hw,hm]
  change ((descendedCoords (restrictQuot ⟨p,hp'⟩)).1,
    (descendedCoords (restrictQuot ⟨p,hp'⟩)).2.1,
    (descendedCoords (restrictQuot ⟨p,hp'⟩)).2.2.1)=(t,0,0)
  rw [h]

theorem wCoordinates_cusp_eqn (t : ℂ) (ht : t^12=1) (m : actualCuspFiber t)
    (hw : m.val∈finiteAffineDomain) : (wCoordTotal m.val).2.2^2=(wCoordTotal m.val).2.1^3 := by
  have he := (actualWZeroHomeo ⟨m.val,hw⟩).property
  have hbase := wCoordinate_base t m hw
  have htot : wCoordTotal m.val=(actualWZeroHomeo ⟨m.val,hw⟩).val := by simp [wCoordTotal,hw]
  rw [← htot] at he
  unfold ThomasYauK3IFT.fW at he
  rw [hbase,ht,sub_self,sub_zero] at he
  exact sub_eq_zero.mp he

theorem no_actual_cusp_immersion {A : Type*} [TopologicalSpace A] [CompactSpace A] [Nonempty A]
    (t : ℂ) (ht : t^12=1) (f : A → actualCuspFiber t) (hc : Continuous f)
    (hSmooth : ∀ (g : A → cuspSmoothSubset t),
      (∀ a, (g a).val=(f a).val) →
      ∀ a : A, ∃ (e : PartialHomeomorph A ℂ) (d : ℂ), a∈e.source ∧ d≠0 ∧
        HasStrictDerivAt ((actualCuspSmoothHomeo t ht) ∘ g ∘ e.symm) d (e a))
    (hCusp : ∀ a : A, f a=cuspPoint t ht →
      ∃ (e : PartialHomeomorph A ℂ) (s : Set ℂ),
      a∈e.source ∧ s∈𝓝 (e a) ∧ (∀ z∈s, (f (e.symm z)).val∈finiteAffineDomain) ∧
      AnalyticAt ℂ (fun z => (wCoordTotal (f (e.symm z)).val).2.1) (e a) ∧
      DifferentiableOn ℂ (fun z => (wCoordTotal (f (e.symm z)).val).2.1) s ∧
      DifferentiableOn ℂ (fun z => (wCoordTotal (f (e.symm z)).val).2.2) s ∧
      Function.Injective (fderiv ℂ (fun z => ((wCoordTotal (f (e.symm z)).val).2.1,
        (wCoordTotal (f (e.symm z)).val).2.2)) (e a))) : False := by
  obtain ⟨a,ha⟩ := compact_map_must_hit_cusp t ht f hc hSmooth
  obtain ⟨e,s,hea,hs,hW,han,hx,hy,hinj⟩ := hCusp a ha
  have h0 : (wCoordTotal (f (e.symm (e a))).val).2.1=0 := by
    rw [e.left_inv hea,ha,(cuspPoint_W t ht).choose_spec]
  exact cusp_param_not_immersion hs h0 han hx hy
    (fun z hz => wCoordinates_cusp_eqn t ht (f (e.symm z)) (hW z hz)) hinj

#print axioms cuspPoint_W
#print axioms wCoordinates_cusp_eqn
#print axioms no_actual_cusp_immersion
end ThomasYauCuspOnePoint
