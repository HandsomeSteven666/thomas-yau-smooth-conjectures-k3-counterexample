import EllipticRegularSheets
open scoped Topology
noncomputable section
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def compactOver (c s : ℝ) (U : Set ℂ) : Set (OnePoint (Scaled c s)) :=
  compactEllipticProjection c s ⁻¹' ((↑) '' U)

def affineToCompactOver (c s : ℝ) (U : Set ℂ) (p : ScaledOver c s U) : compactOver c s U :=
  ⟨(p.val : OnePoint (Scaled c s)),⟨p.val.val.1,p.property,rfl⟩⟩

def compactOverHomeo (c s : ℝ) (U : Set ℂ) : ScaledOver c s U ≃ₜ compactOver c s U := by
  let f := affineToCompactOver c s U
  have hf : Continuous f := (OnePoint.continuous_coe.comp continuous_subtype_val).subtype_mk _
  have hfi : Function.Injective f := fun p q h => Subtype.ext (OnePoint.coe_injective (congrArg Subtype.val h))
  have hfs : Function.Surjective f := by
    rintro ⟨p,hp⟩
    induction p using OnePoint.rec with
    | infty => simp [compactOver,compactEllipticProjection] at hp
    | coe p =>
      obtain ⟨x,hx,hxx⟩ := hp
      have he : x=p.val.1 := OnePoint.coe_injective hxx
      exact ⟨⟨p,he ▸ hx⟩,rfl⟩
  have he : IsEmbedding f := by
    apply IsEmbedding.of_comp (f := f) (g := Subtype.val) hf continuous_subtype_val
    exact (OnePoint.isOpenEmbedding_coe (X := Scaled c s)).isEmbedding.comp (show IsEmbedding (Subtype.val : ScaledOver c s U → Scaled c s) from IsEmbedding.subtypeVal)
  exact he.toHomeomorphOfSurjective hfs

def scaledColor (c s : ℝ) (U : Set ℂ) (f : ℂ→ℂ) (p : ScaledOver c s U) : Bool :=
  if p.val.val.2=f p.val.val.1 then true else false

theorem scaledColor_cont (c s : ℝ) (U : Set ℂ) (f : ℂ→ℂ) (hopen : IsOpen (scaledSheetSet c s U f))
    (hclosed : IsClosed (scaledSheetSet c s U f)) : Continuous (scaledColor c s U f) := by
  have h := isClopen_iff_frontier_eq_empty.mp ⟨hclosed,hopen⟩
  change Continuous (Set.piecewise (scaledSheetSet c s U f) (fun _ => true) (fun _ => false))
  apply continuous_piecewise _ continuous_const.continuousOn continuous_const.continuousOn
  intro p hp
  rw [h] at hp
  exact False.elim hp

def scaledTwoSheetHomeo (c s : ℝ) (U : Set ℂ) (f : ℂ→ℂ) (hf : ContinuousOn f U)
    (hfs : ∀ x∈U, f x≠ -f x ∧ (f x)^2=scaledQ c s x ∧ ∀ y, y^2=scaledQ c s x ↔ y=f x∨y= -f x) :
    ScaledOver c s U ≃ₜ U×Bool := by
  let h (p : ScaledOver c s U) := (scaledProjection c s U p,scaledColor c s U f p)
  have hc : (scaledSheetSet c s U f)ᶜ=scaledSheetSet c s U (fun x => -f x) := by
    ext p
    change (¬p.val.val.2=f p.val.val.1) ↔ p.val.val.2= -f p.val.val.1
    have hh := hfs p.val.val.1 p.property
    have hp := (hh.2.2 _).mp p.val.property
    exact ⟨fun hn => hp.resolve_left hn,fun hn he => hh.1 (he.symm.trans hn)⟩
  have hcl := scaled_sheet_closed c s U f hf
  have hop : IsOpen (scaledSheetSet c s U f) := by
    have hh := (scaled_sheet_closed c s U (fun x => -f x) hf.neg).isOpen_compl
    rwa [← hc,compl_compl] at hh
  have hcont : Continuous h := (scaled_continuous_projection c s U).prodMk (scaledColor_cont c s U f hop hcl)
  let pmap : U × Bool → ℂ × ℂ := fun p => (p.1.val, if p.2 then f p.1.val else -f p.1.val)
  have hpmap : Continuous pmap := by
    have h1 : Continuous (fun p : U×Bool => p.1.val) := continuous_subtype_val.comp continuous_fst
    have h2 : Continuous (fun p : U×Bool => f p.1.val) := (continuousOn_iff_continuous_restrict.mp hf).comp continuous_fst
    have hset : IsClopen {p : U×Bool | p.2=true} := ⟨isClosed_eq continuous_snd continuous_const,(isOpen_discrete {true}).preimage continuous_snd⟩
    have hfront := isClopen_iff_frontier_eq_empty.mp hset
    apply h1.prodMk
    change Continuous (Set.piecewise {p : U×Bool | p.2=true} (fun p => f p.1.val) (fun p => -f p.1.val))
    apply continuous_piecewise _ h2.continuousOn h2.neg.continuousOn
    intro p hp
    rw [hfront] at hp
    exact False.elim hp
  let g : U × Bool → ScaledOver c s U := fun p =>
    ⟨⟨pmap p,by
      have hs := (hfs _ p.1.property).2.1
      cases hb : p.2 <;> simp [pmap,hb,hs,scaledQ] at *⟩,p.1.property⟩
  have hg : Continuous g := (hpmap.subtype_mk _).subtype_mk _
  have hl : Function.LeftInverse g h := by
    intro p
    have hp := ((hfs _ p.property).2.2 _).mp p.val.property
    apply Subtype.ext; apply Subtype.ext; apply Prod.ext
    · rfl
    · rcases hp with hp|hp
      · simp [g,pmap,h,scaledProjection,scaledColor,hp]
      · have hh := (hfs _ p.property).1
        have hne : p.val.val.2≠f p.val.val.1 := fun h => hh (h.symm.trans hp)
        simp [g,pmap,h,scaledProjection,scaledColor,hne,hp,hh.symm]
  have hr : Function.RightInverse g h := by
    intro p
    apply Prod.ext
    · rfl
    · have hne := (hfs _ p.1.property).1
      cases hb : p.2 <;> simp [h,g,pmap,scaledColor,hb,hne.symm]
  exact ⟨⟨h,g,hl,hr⟩,hcont,hg⟩

theorem compact_regular_double_cover (c s : ℝ) (x : ℂ) (hx : x∉branchValues c s) :
    ∃ U : Set ℂ, IsOpen U ∧ x∈U ∧ U⊆(branchValues c s)ᶜ ∧
      ∃ e : compactOver c s U ≃ₜ U×Bool,
        ∀ p, compactEllipticProjection c s p.val=((e p).1.val : OnePoint ℂ) := by
  obtain ⟨U,hU,hxU,f,hf,hfs⟩ := scaled_local_two_continuous_sheets c s x
    (fun h => hx ((scaledQ_zero c s x).mp h))
  have hsub : U⊆(branchValues c s)ᶜ := by
    intro y hy hb
    have h := (hfs y hy).2.1
    rw [(scaledQ_zero c s y).mpr hb] at h
    have hz := pow_eq_zero h
    exact (hfs y hy).1 (by rw [hz,neg_zero])
  let H := compactOverHomeo c s U
  let e := H.symm.trans (scaledTwoSheetHomeo c s U f hf hfs)
  refine ⟨U,hU,hxU,hsub,e,fun p => ?_⟩
  have hh : (affineToCompactOver c s U (H.symm p)).val=p.val :=
    congrArg (fun x : compactOver c s U => x.val) (H.apply_symm_apply p)
  rw [← hh]
  rfl

#print axioms compact_regular_double_cover
end ThomasYauInner
