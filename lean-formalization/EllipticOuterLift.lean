import EllipticOuterRoots
open scoped Topology
noncomputable section
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def exteriorLiftPoint (c s : ℝ) (i : Fin 3) (b : Bool) (x : ℂ) : Scaled c s :=
  ⟨(x,if b then exteriorRoot c s i x else -exteriorRoot c s i x),by
    cases b <;> simp [exteriorRoot_sq,scaledQ]⟩

def exteriorLift (c s : ℝ) (i : Fin 3) (b : Bool) (p : actualOuterCompact c s i) : OnePoint (Scaled c s) :=
  OnePoint.map (exteriorLiftPoint c s i b) p.val

theorem exteriorLift_projection (c s : ℝ) (i : Fin 3) (b : Bool) (p : actualOuterCompact c s i) :
    compactEllipticProjection c s (exteriorLift c s i b p)=p.val := by
  obtain ⟨p,hp⟩ := p
  induction p using OnePoint.rec <;> rfl

theorem exteriorLiftPoint_cont (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) (b : Bool) :
    ContinuousOn (exteriorLiftPoint c s i b) (actualOuterFace c s i) := by
  have hh := exteriorRoot_cont c s hc hs i
  cases b
  · exact continuousOn_iff_continuous_restrict.mpr ((continuousOn_iff_continuous_restrict.mp (continuousOn_id.prodMk hh.neg)).subtype_mk _)
  · exact continuousOn_iff_continuous_restrict.mpr ((continuousOn_iff_continuous_restrict.mp (continuousOn_id.prodMk hh)).subtype_mk _)

def outerFinite (c s : ℝ) (i : Fin 3) : Set (actualOuterCompact c s i) := {p | p.val≠OnePoint.infty}

def outerFiniteParam (c s : ℝ) (i : Fin 3) (p : actualOuterFace c s i) : outerFinite c s i :=
  ⟨⟨(p.val : OnePoint ℂ),Or.inl ⟨p.val,p.property,rfl⟩⟩,OnePoint.coe_ne_infty _⟩

def outerFiniteHomeo (c s : ℝ) (i : Fin 3) : actualOuterFace c s i ≃ₜ outerFinite c s i := by
  let f := outerFiniteParam c s i
  have hf : Continuous f := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _ |>.subtype_mk _
  have hfs : Function.Surjective f := by
    rintro ⟨⟨p,hp⟩,hn⟩
    induction p using OnePoint.rec with
    | infty => exact False.elim (hn rfl)
    | coe p =>
      have hh : p∈actualOuterFace c s i := by
        rcases hp with ⟨q,hq,hqp⟩|hp
        · exact (OnePoint.coe_injective hqp) ▸ hq
        · exact False.elim (OnePoint.coe_ne_infty _ hp)
      exact ⟨⟨p,hh⟩,rfl⟩
  have he : IsEmbedding f := by
    let g : outerFinite c s i → OnePoint ℂ := Subtype.val ∘ Subtype.val
    have hg : Continuous g := continuous_subtype_val.comp continuous_subtype_val
    apply IsEmbedding.of_comp (f:=f) (g:=g) hf hg
    exact OnePoint.isOpenEmbedding_coe.isEmbedding.comp
      (show IsEmbedding (Subtype.val : actualOuterFace c s i → ℂ) from IsEmbedding.subtypeVal)
  exact he.toHomeomorphOfSurjective hfs

theorem exteriorLift_cont (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i : Fin 3) (b : Bool) :
    Continuous (exteriorLift c s i b) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.val=OnePoint.infty
  · rw [ContinuousAt,show exteriorLift c s i b p=OnePoint.infty by simp [exteriorLift,hp]]
    apply OnePoint.le_nhds_infty.mpr
    intro K hK hKc
    let L : Set ℂ := (fun x : Scaled c s => x.val.1) '' K
    have hL : IsCompact L := hKc.image (continuous_fst.comp continuous_subtype_val)
    have hN : ((↑) '' Lᶜ ∪ {OnePoint.infty} : Set (OnePoint ℂ))∈𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨hL.isClosed,hL⟩
    have hpN : ((Subtype.val : actualOuterCompact c s i → OnePoint ℂ) ⁻¹'
      ((↑) '' Lᶜ ∪ {OnePoint.infty}))∈𝓝 p := by
      apply continuous_subtype_val.continuousAt.preimage_mem_nhds
      rwa [hp]
    change exteriorLift c s i b ⁻¹' ((↑) '' Kᶜ ∪ {OnePoint.infty})∈𝓝 p
    filter_upwards [hpN] with u hu
    obtain ⟨u,hu'⟩ := u
    induction u using OnePoint.rec with
    | infty => exact Or.inr rfl
    | coe u =>
      rcases hu with ⟨v,hv,hvu⟩|hu
      · have hnu : u∉L := (OnePoint.coe_injective hvu) ▸ hv
        exact Or.inl ⟨exteriorLiftPoint c s i b u,fun h => hnu ⟨_,h,rfl⟩,rfl⟩
      · exact False.elim (OnePoint.coe_ne_infty _ hu)
  · have hO : IsOpen (outerFinite c s i) := isOpen_ne.preimage continuous_subtype_val
    let H := outerFiniteHomeo c s i
    have hcont : Continuous (fun u : outerFinite c s i => exteriorLift c s i b u.val) := by
      have hh := OnePoint.continuous_coe.comp
        ((continuousOn_iff_continuous_restrict.mp (exteriorLiftPoint_cont c s hc.1 hs i b)).comp H.symm.continuous)
      apply hh.congr
      intro u
      have he := congrArg (fun v : outerFinite c s i => v.val.val) (H.apply_symm_apply u)
      change ((H.symm u).val : OnePoint ℂ)=u.val.val at he
      change (exteriorLiftPoint c s i b (H.symm u).val : OnePoint (Scaled c s))=
        OnePoint.map (exteriorLiftPoint c s i b) u.val.val
      rw [← he]
      rfl
    exact (continuousOn_iff_continuous_restrict.mpr hcont).continuousAt (hO.mem_nhds hp)

def exteriorLiftHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i : Fin 3) (b : Bool) :
    triangleSimplex ≃ₜ Set.range (exteriorLift c s i b) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  let H := actualOuterFaceHomeo c s hc.1 hs i
  let f := exteriorLift c s i b
  let g : triangleSimplex → Set.range f := fun x => ⟨f (H x),⟨H x,rfl⟩⟩
  have hg : Continuous g := ((exteriorLift_cont c s hc hs i b).comp H.continuous).subtype_mk _
  have hi : Function.Injective g := by
    intro x y h
    apply H.injective
    apply Subtype.ext
    have hh := congrArg (fun z : Set.range f => compactEllipticProjection c s z.val) h
    change compactEllipticProjection c s (f (H x))=compactEllipticProjection c s (f (H y)) at hh
    rwa [exteriorLift_projection,exteriorLift_projection] at hh
  have hsur : Function.Surjective g := by
    rintro ⟨p,x,rfl⟩
    exact ⟨H.symm x,Subtype.ext (congrArg f (H.apply_symm_apply x))⟩
  exact (hg.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hsur

#print axioms exteriorLift_cont
#print axioms exteriorLiftHomeo
end ThomasYauInner
