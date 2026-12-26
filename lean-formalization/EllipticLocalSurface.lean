import EllipticConnected
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem compactElliptic_local_plane (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (p : OnePoint (Scaled c s)) :
    ∃ U : Set ℂ, IsOpen U ∧ ∃ f : U→OnePoint (Scaled c s), IsOpenEmbedding f ∧ p∈Set.range f := by
  induction p using OnePoint.rec with
  | infty =>
    let R := 2*|s|+1
    have hR : 0<R := by dsimp [R]; positivity
    have hss : s^2≤R^2/4 := by dsimp [R]; nlinarith [sq_abs s,abs_nonneg s]
    let H := infinityOpenHomeo c s R hc hR hss
    let f := (Subtype.val : infinityOpen c s R→OnePoint (Scaled c s)) ∘ H
    have hf : IsOpenEmbedding f := (infinityOpen_open c s R hc hR hss).isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding
    have hmem : OnePoint.infty∈infinityOpen c s R := by simp [infinityOpen]
    exact ⟨_,isOpen_ball,f,hf,⟨H.symm ⟨_,hmem⟩,by simp [f]⟩⟩
  | coe p =>
    let x := p.val.1
    by_cases hb : x∈branchValues c s
    · obtain ⟨U,hU,hx,H⟩ := scaled_all_finite_branch_charts c s hs x hb
      obtain ⟨H,hH⟩ := H
      let toAffine : ScaledOver c s U→Scaled c s := Subtype.val
      have hA : IsOpenEmbedding toAffine := (hU.preimage (continuous_fst.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal
      let f : ScaledSquare x U→OnePoint (Scaled c s) := OnePoint.some ∘ toAffine ∘ H.symm
      have hf : IsOpenEmbedding f := OnePoint.isOpenEmbedding_coe.comp (hA.comp H.symm.isOpenEmbedding)
      have hV : IsOpen {w : ℂ | w^2+x∈U} := hU.preimage ((continuous_id.pow 2).add continuous_const)
      exact ⟨_, hV,f,hf,⟨H ⟨p,hx⟩,by simp [f,toAffine]⟩⟩
    · obtain ⟨U,hU,hx,f,hP,hN,hdis,hunion,hp,hn⟩ :=
        scaled_actual_local_sheet_homeos c s x (fun h => hb ((scaledQ_zero c s x).mp h))
      let p' : ScaledOver c s U := ⟨p,hx⟩
      have hmem : p'∈scaledSheetSet c s U f ∪ scaledSheetSet c s U (fun x => -f x) := by rw [hunion]; exact mem_univ _
      have hA : IsOpenEmbedding (Subtype.val : ScaledOver c s U→Scaled c s) :=
        (hU.preimage (continuous_fst.comp continuous_subtype_val)).isOpenEmbedding_subtypeVal
      rcases hmem with hpos|hneg
      · obtain ⟨H⟩ := hp
        let g : U→OnePoint (Scaled c s) := OnePoint.some ∘ (Subtype.val : ScaledOver c s U→Scaled c s) ∘
          (Subtype.val : scaledSheetSet c s U f→ScaledOver c s U) ∘ H.symm
        have hg : IsOpenEmbedding g := OnePoint.isOpenEmbedding_coe.comp
          (hA.comp (hP.isOpenEmbedding_subtypeVal.comp H.symm.isOpenEmbedding))
        exact ⟨U,hU,g,hg,⟨H ⟨p',hpos⟩,by simp [g,p']⟩⟩
      · obtain ⟨H⟩ := hn
        let g : U→OnePoint (Scaled c s) := OnePoint.some ∘ (Subtype.val : ScaledOver c s U→Scaled c s) ∘
          (Subtype.val : scaledSheetSet c s U (fun x => -f x)→ScaledOver c s U) ∘ H.symm
        have hg : IsOpenEmbedding g := OnePoint.isOpenEmbedding_coe.comp
          (hA.comp (hN.isOpenEmbedding_subtypeVal.comp H.symm.isOpenEmbedding))
        exact ⟨U,hU,g,hg,⟨H ⟨p',hneg⟩,by simp [g,p']⟩⟩

theorem compactElliptic_surface (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    CompactSpace (OnePoint (Scaled c s)) ∧ T2Space (OnePoint (Scaled c s)) ∧
    PathConnectedSpace (OnePoint (Scaled c s)) ∧
    ∀ p : OnePoint (Scaled c s), ∃ U : Set ℂ, IsOpen U ∧
      ∃ f : U→OnePoint (Scaled c s), IsOpenEmbedding f ∧ p∈Set.range f := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  exact ⟨inferInstance,inferInstance,compactElliptic_pathConnected c s hc hs,compactElliptic_local_plane c s hc hs⟩

#print axioms compactElliptic_surface
end ThomasYauInner
