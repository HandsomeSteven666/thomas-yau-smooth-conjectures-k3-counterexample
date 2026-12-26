import EllipticRegularDifferential
open scoped Topology
noncomputable section
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

-- Functions and local embeddings are the actual affine cubic coordinates.
structure AffineComplexChart (c s : ℝ) where
  domain : Set ℂ
  open_domain : IsOpen domain
  param : domain → Scaled c s
  open_param : IsOpenEmbedding param
  X : ℂ → ℂ
  Y : ℂ → ℂ
  X_hol : DifferentiableOn ℂ X domain
  Y_hol : DifferentiableOn ℂ Y domain
  actual : ∀ w : domain, (param w).val=(X w.val,Y w.val)
  coord : ℂ × ℂ → ℂ
  coord_hol : ∀ w : domain, DifferentiableAt ℂ coord (param w).val
  inverse : ∀ w : domain, coord (param w).val=w.val

def regularComplexChart (c s : ℝ) (U : Set ℂ) (hU : IsOpen U) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f U) (hsq : ∀ x∈U, (f x)^2=scaledQ c s x)
    (hop : IsOpen (scaledSheetSet c s U f)) : AffineComplexChart c s := by
  let H := scaledSheetHomeo c s U f hf.continuousOn hsq
  let p : U → Scaled c s := (Subtype.val : ScaledOver c s U → Scaled c s) ∘
    (Subtype.val : scaledSheetSet c s U f→ScaledOver c s U) ∘ H.symm
  have hA : IsOpenEmbedding (Subtype.val : ScaledOver c s U → Scaled c s) :=
    (hU.preimage (continuous_fst.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal
  exact ⟨U,hU,p,hA.comp (hop.isOpenEmbedding_subtypeVal.comp H.symm.isOpenEmbedding),
    id,f,differentiableOn_id,hf,fun _ => rfl,Prod.fst,fun _ => differentiableAt_fst,fun _ => rfl⟩

def branchComplexChart (c s : ℝ) (a : ℂ) (U : Set ℂ) (hU : IsOpen U) (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g U)
    (he : ∀ x∈U, g x≠0 ∧ ∀ y : ℂ, y^2=scaledQ c s x ↔ (y/g x)^2=x-a) : AffineComplexChart c s := by
  let V : Set ℂ := {w | w^2+a∈U}
  let H := scaledBranchCoordinate c s a U g hg.continuousOn he
  let p : V → Scaled c s := (Subtype.val : ScaledOver c s U → Scaled c s) ∘ H.symm
  have hA : IsOpenEmbedding (Subtype.val : ScaledOver c s U → Scaled c s) :=
    (hU.preimage (continuous_fst.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal
  have hDh (w : ℂ) (hw : w∈V) : DifferentiableAt ℂ (fun z : ℂ => g (z^2+a)) w :=
    ((hg _ hw).differentiableAt (hU.mem_nhds hw)).comp w ((differentiableAt_id.pow 2).add_const a)
  refine ⟨V,hU.preimage ((continuous_id.pow 2).add continuous_const),p,hA.comp H.symm.isOpenEmbedding,
    (fun w => w^2+a),(fun w => w*g (w^2+a)),by fun_prop,fun w hw =>
      (differentiableAt_id.mul (hDh w hw)).differentiableWithinAt,fun _ => rfl,
    (fun z => z.2/g z.1),?_ ,?_⟩
  · intro w
    have hh := (hg _ w.property).differentiableAt (hU.mem_nhds w.property)
    have hh2 : DifferentiableAt ℂ (fun z : ℂ × ℂ => g z.1) (p w).val := hh.comp (p w).val differentiableAt_fst
    have hn : (fun z : ℂ × ℂ => g z.1) (p w).val≠0 := (he _ w.property).1
    have hy : DifferentiableAt ℂ (fun z : ℂ × ℂ => z.2) (p w).val := differentiableAt_snd
    simpa [div_eq_mul_inv] using hy.mul (hh2.inv hn)
  · intro w
    change w.val*g (w.val^2+a)/g (w.val^2+a)=w.val
    exact mul_div_cancel_right₀ _ (he _ w.property).1

theorem affineComplexChart_cover (c s : ℝ) (hs : s≠0) (p : Scaled c s) :
    ∃ A : AffineComplexChart c s, p∈Set.range A.param := by
  let x := p.val.1
  by_cases hb : x∈branchValues c s
  · obtain ⟨U,hU,hx,g,hg,he⟩ := scaled_holomorphic_branch_square_model c s hs x hb
    let A := branchComplexChart c s x U hU g hg he
    let H := scaledBranchCoordinate c s x U g hg.continuousOn he
    exact ⟨A,⟨H ⟨p,hx⟩,by change (H.symm (H ⟨p,hx⟩)).val=p; rw [H.symm_apply_apply]⟩⟩
  · obtain ⟨U,hU,hx,f,hf,hfs⟩ := scaled_local_two_holomorphic_sheets c s x
        (fun hh => hb ((scaledQ_zero c s x).mp hh))
    have hc : (scaledSheetSet c s U f)ᶜ=scaledSheetSet c s U (fun x => -f x) := by
      ext p
      change (¬p.val.val.2=f p.val.val.1) ↔ p.val.val.2= -f p.val.val.1
      have hh := hfs p.val.val.1 p.property
      have hp := (hh.2.2 _).mp p.val.property
      exact ⟨fun hn => hp.resolve_left hn,fun hn he => hh.1 (he.symm.trans hn)⟩
    have hP : IsOpen (scaledSheetSet c s U f) := by
      have hh := (scaled_sheet_closed c s U (fun x => -f x) hf.neg.continuousOn).isOpen_compl
      rwa [← hc,compl_compl] at hh
    have hN : IsOpen (scaledSheetSet c s U (fun x => -f x)) := by
      rw [← hc]; exact (scaled_sheet_closed c s U f hf.continuousOn).isOpen_compl
    have hsq x hx := (hfs x hx).2.1
    have hnsq (x : ℂ) (hx : x∈U) : (-f x)^2=scaledQ c s x := by simpa using hsq x hx
    let p' : ScaledOver c s U := ⟨p,hx⟩
    have hh := ((hfs x hx).2.2 _).mp p.property
    rcases hh with hp|hn
    · let A := regularComplexChart c s U hU f hf hsq hP
      let H := scaledSheetHomeo c s U f hf.continuousOn hsq
      exact ⟨A,⟨H ⟨p',hp⟩,by change (H.symm (H ⟨p',hp⟩)).val.val=p; rw [H.symm_apply_apply]⟩⟩
    · let A := regularComplexChart c s U hU (fun z => -f z) hf.neg hnsq hN
      let H := scaledSheetHomeo c s U (fun z => -f z) hf.neg.continuousOn hnsq
      exact ⟨A,⟨H ⟨p',hn⟩,by change (H.symm (H ⟨p',hn⟩)).val.val=p; rw [H.symm_apply_apply]⟩⟩

def affineTransition (c s : ℝ) (A B : AffineComplexChart c s) (z : ℂ) : ℂ :=
  B.coord (A.X z,A.Y z)

theorem affineTransition_holomorphic (c s : ℝ) (A B : AffineComplexChart c s)
    (w : A.domain) (v : B.domain) (h : A.param w=B.param v) :
    DifferentiableAt ℂ (affineTransition c s A B) w.val := by
  have ha := A.actual w
  have hb := B.coord_hol v
  rw [← h,ha] at hb
  exact hb.comp w.val
    (((A.X_hol _ w.property).differentiableAt (A.open_domain.mem_nhds w.property)).prodMk
      ((A.Y_hol _ w.property).differentiableAt (A.open_domain.mem_nhds w.property)))

#print axioms affineComplexChart_cover
#print axioms affineTransition_holomorphic
end ThomasYauInner
