import EllipticBaseEdges
open scoped Topology
noncomputable section
open Set Metric Topology Filter Classical
namespace ThomasYauInner

def innerEdgeParam (i : Fin 3) (t : unitInterval) : ℝ × ℝ :=
  if i=0 then (t.val,1-t.val) else if i=1 then (0,t.val) else (t.val,0)

theorem innerEdgeParam_mem (i : Fin 3) (t : unitInterval) : innerEdgeParam i t∈innerEdge i := by
  fin_cases i <;> norm_num [innerEdge,innerEdgeParam,baryCoord,triangleSimplex,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
    exact ⟨t.property.1,t.property.2⟩

def innerEdgeHomeo (i : Fin 3) : unitInterval ≃ₜ innerEdge i := by
  let f : unitInterval → innerEdge i := fun t => ⟨innerEdgeParam i t,innerEdgeParam_mem i t⟩
  have hf : Continuous f := by
    apply Continuous.subtype_mk
    change Continuous (fun t : unitInterval => innerEdgeParam i t)
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> simp [innerEdgeParam,h0,h1] <;> constructor <;> fun_prop
  have hi : Function.Injective f := by
    intro t u h
    have he := congrArg Subtype.val h
    apply Subtype.ext
    fin_cases i <;> simp [f,innerEdgeParam,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at he <;> tauto
  have hsur : Function.Surjective f := by
    rintro ⟨p,hp⟩
    have h1 : 0≤p.1 := hp.1.1
    have h2 : 0≤p.2 := hp.1.2.1
    have hs : p.1+p.2≤1 := hp.1.2.2
    fin_cases i
    · let t : unitInterval := ⟨p.1,h1,by linarith⟩
      have hh := hp.2
      norm_num [baryCoord] at hh
      exact ⟨t,Subtype.ext (Prod.ext rfl (by change 1-p.1=p.2; linarith))⟩
    · let t : unitInterval := ⟨p.2,h2,by linarith⟩
      have hh := hp.2
      norm_num [baryCoord] at hh
      exact ⟨t,Subtype.ext (Prod.ext hh.symm rfl)⟩
    · let t : unitInterval := ⟨p.1,h1,by linarith⟩
      have hh := hp.2
      norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at hh
      exact ⟨t,Subtype.ext (Prod.ext rfl hh.symm)⟩
  exact (hf.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hsur

theorem outerRay_bary (k : Fin 3) (t : ℝ) : baryCoord k (outerRay k t)=1+2*t := by
  fin_cases k <;> norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> ring

theorem outerRay_cont (k : Fin 3) : Continuous (outerRay k) := by
  change Continuous (fun t : ℝ => outerRay k t)
  by_cases h0 : k=0 <;> by_cases h1 : k=1 <;> simp only [outerRay,h0,h1,if_true,if_false,show (1:Fin 3)≠0 by decide] <;> fun_prop

theorem baryCoord_cont (k : Fin 3) : Continuous (baryCoord k) := by
  change Continuous (fun p : ℝ × ℝ => baryCoord k p)
  by_cases h0 : k=0 <;> by_cases h1 : k=1 <;> simp [baryCoord,h0,h1] <;> fun_prop

def outerEdgeParam (k : Fin 3) (t : unitInterval) : OnePoint (ℝ × ℝ) :=
  if t.val=0 then OnePoint.infty else (outerRay k (t.val⁻¹-1) : OnePoint (ℝ × ℝ))

theorem outerEdgeParam_cont (k : Fin 3) : Continuous (outerEdgeParam k) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases ht : t.val=0
  · rw [ContinuousAt,show outerEdgeParam k t=OnePoint.infty by simp [outerEdgeParam,ht]]
    apply OnePoint.le_nhds_infty.mpr
    intro K hK hKc
    obtain ⟨M,hM⟩ := (hKc.image (baryCoord_cont k)).bddAbove
    let δ := (max M 1+2)⁻¹
    have hδ : 0<δ := inv_pos.mpr (by linarith [le_max_right M 1])
    have hn : {u : unitInterval | u.val<δ}∈𝓝 t := (isOpen_lt continuous_subtype_val continuous_const).mem_nhds (by change t.val<δ; rwa [ht])
    change outerEdgeParam k ⁻¹' ((↑) '' Kᶜ ∪ {OnePoint.infty}) ∈ 𝓝 t
    filter_upwards [hn] with u hu
    change outerEdgeParam k u∈((↑) '' Kᶜ ∪ {OnePoint.infty})
    by_cases hu0 : u.val=0
    · simp [outerEdgeParam,hu0]
    · rw [outerEdgeParam,if_neg hu0]
      refine Or.inl ⟨_,?_ ,rfl⟩
      intro hK
      have hh := hM ⟨_,hK,rfl⟩
      change baryCoord k (outerRay k (u.val⁻¹-1))≤M at hh
      rw [outerRay_bary] at hh
      have hu1 : u.val<δ := hu
      have hpos : 0<max M 1+2 := by linarith [le_max_right M 1]
      have hi := (lt_inv_comm₀ hpos (lt_of_le_of_ne u.property.1 (Ne.symm hu0))).mpr hu1
      linarith [le_max_left M 1,le_max_right M 1]
  · let U := {u : unitInterval | u.val≠0}
    have hU : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hh : ContinuousOn (fun u : unitInterval => outerRay k (u.val⁻¹-1)) U := by
      intro u hu
      exact ((outerRay_cont k).continuousAt.comp'
        ((continuous_subtype_val.continuousAt.inv₀ hu).sub continuousAt_const)).continuousWithinAt
    have hg : ContinuousOn (outerEdgeParam k) U := (OnePoint.continuous_coe.comp_continuousOn hh).congr
      (fun u hu => by simp [outerEdgeParam,show u.val≠0 from hu])
    exact hg.continuousAt (hU.mem_nhds ht)

def outerEdgeHomeo (k : Fin 3) : unitInterval ≃ₜ outerEdge k := by
  let f : unitInterval → outerEdge k := fun t => ⟨outerEdgeParam k t,by
    by_cases ht : t.val=0
    · exact Or.inr (by simp [outerEdgeParam,ht])
    · have hp : 0<t.val := lt_of_le_of_ne t.property.1 (Ne.symm ht)
      have h : 0≤t.val⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ hp).mpr t.property.2)
      exact Or.inl ⟨outerRay k (t.val⁻¹-1),⟨_,h,rfl⟩,by simp [outerEdgeParam,ht]⟩⟩
  have hf : Continuous f := (outerEdgeParam_cont k).subtype_mk _
  have hi : Function.Injective f := by
    intro t u h
    have he := congrArg (fun z : outerEdge k => z.val) h
    by_cases ht : t.val=0 <;> by_cases hu : u.val=0
    · exact Subtype.ext (ht.trans hu.symm)
    · simp [f,outerEdgeParam,ht,hu] at he
    · simp [f,outerEdgeParam,ht,hu] at he
    · have hr : outerRay k (t.val⁻¹-1)=outerRay k (u.val⁻¹-1) :=
        OnePoint.coe_injective (by simpa [f,outerEdgeParam,ht,hu] using he)
      have hh := congrArg (baryCoord k) hr
      rw [outerRay_bary,outerRay_bary] at hh
      exact Subtype.ext (inv_injective (by linarith))
  have hsur : Function.Surjective f := by
    rintro ⟨p,hp⟩
    rcases hp with ⟨x,⟨u,hu,rfl⟩,rfl⟩|hp
    · change 0≤u at hu
      have hpos : 0<u+1 := by linarith
      let t : unitInterval := ⟨(u+1)⁻¹,inv_nonneg.mpr hpos.le,(inv_le_one₀ hpos).mpr (by linarith)⟩
      have ht : t.val≠0 := inv_ne_zero hpos.ne'
      exact ⟨t,Subtype.ext (by simp [f,outerEdgeParam,ht,t])⟩
    · have hp' : p=OnePoint.infty := hp
      subst p
      exact ⟨0,Subtype.ext (by simp [f,outerEdgeParam])⟩
  exact (hf.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hsur

#print axioms innerEdgeHomeo
#print axioms outerEdgeHomeo
end ThomasYauInner
