import EllipticTriangleLift
open scoped Topology
noncomputable section
open Set Metric Topology Filter
namespace ThomasYauInner

def exteriorQuadrant : Set (ℝ × ℝ) := {p | 0≤p.1 ∧ 0≤p.2 ∧ 1≤p.1+p.2}
def exteriorTriangle : Set (OnePoint (ℝ × ℝ)) := (↑) '' exteriorQuadrant ∪ {OnePoint.infty}
def triangleRadius (p : ℝ × ℝ) : ℝ := p.1+p.2
def radialInversion (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1/(triangleRadius p)^2,p.2/(triangleRadius p)^2)

theorem radialInversion_radius (p : ℝ × ℝ) (hp : triangleRadius p≠0) :
    triangleRadius (radialInversion p)=(triangleRadius p)⁻¹ := by
  unfold radialInversion triangleRadius at *
  field_simp [hp] <;> ring

theorem radialInversion_involutive (p : ℝ × ℝ) (hp : triangleRadius p≠0) :
    radialInversion (radialInversion p)=p := by
  change ((radialInversion p).1/(triangleRadius (radialInversion p))^2,
    (radialInversion p).2/(triangleRadius (radialInversion p))^2)=p
  rw [radialInversion_radius p hp]
  apply Prod.ext <;> change _ / (triangleRadius p)⁻¹ ^ 2 = _ <;> unfold radialInversion <;>
    field_simp [hp]

theorem simplex_radius_pos (p : triangleSimplex) (hp : p.val≠0) : 0<triangleRadius p.val := by
  have h : 0≤p.val.1+p.val.2 := add_nonneg p.property.1 p.property.2.1
  apply lt_of_le_of_ne h
  intro hh
  apply hp
  apply Prod.ext <;> change _=0 <;> linarith [p.property.1,p.property.2.1]

theorem radialInversion_mem_exterior (p : triangleSimplex) (hp : p.val≠0) :
    radialInversion p.val∈exteriorQuadrant := by
  have hr := simplex_radius_pos p hp
  refine ⟨div_nonneg p.property.1 (sq_nonneg _),div_nonneg p.property.2.1 (sq_nonneg _),?_⟩
  change 1≤triangleRadius (radialInversion p.val)
  rw [radialInversion_radius _ hr.ne']
  exact (one_le_inv₀ hr).mpr p.property.2.2

theorem radialInversion_mem_simplex (p : exteriorQuadrant) :
    radialInversion p.val∈triangleSimplex := by
  have hr : 0<triangleRadius p.val := lt_of_lt_of_le zero_lt_one p.property.2.2
  refine ⟨div_nonneg p.property.1 (sq_nonneg _),div_nonneg p.property.2.1 (sq_nonneg _),?_⟩
  change triangleRadius (radialInversion p.val)≤1
  rw [radialInversion_radius _ hr.ne']
  exact (inv_le_one₀ hr).mpr p.property.2.2

def exteriorTriangleParam (p : triangleSimplex) : OnePoint (ℝ × ℝ) :=
  if p.val=0 then OnePoint.infty else (radialInversion p.val : OnePoint (ℝ × ℝ))

theorem exteriorTriangleParam_cont : Continuous exteriorTriangleParam := by
  apply continuous_iff_continuousAt.mpr
  intro p
  by_cases hp : p.val=0
  · rw [ContinuousAt,show exteriorTriangleParam p=OnePoint.infty by simp [exteriorTriangleParam,hp]]
    apply OnePoint.le_nhds_infty.mpr
    intro K hK hKc
    obtain ⟨M,hM⟩ := (hKc.image (show Continuous triangleRadius by unfold triangleRadius; fun_prop)).bddAbove
    have hr : Continuous (fun u : triangleSimplex => triangleRadius u.val) :=
      (show Continuous triangleRadius by unfold triangleRadius; fun_prop).comp continuous_subtype_val
    let δ := (max M 1+1)⁻¹
    have hδ : 0<δ := inv_pos.mpr (by linarith [le_max_right M 1])
    have hN : {u : triangleSimplex | triangleRadius u.val<δ}∈𝓝 p := by
      apply (isOpen_lt hr continuous_const).mem_nhds
      change triangleRadius p.val<δ
      rw [hp]
      simpa [triangleRadius] using hδ
    change exteriorTriangleParam ⁻¹' ((↑) '' Kᶜ ∪ {OnePoint.infty}) ∈ 𝓝 p
    filter_upwards [hN] with u hu
    change exteriorTriangleParam u∈((↑) '' Kᶜ ∪ {OnePoint.infty})
    by_cases hu0 : u.val=0
    · simp [exteriorTriangleParam,hu0]
    · rw [exteriorTriangleParam,if_neg hu0]
      refine Or.inl ⟨radialInversion u.val,?_ ,rfl⟩
      intro hk
      have hh := hM ⟨_,hk,rfl⟩
      have hr0 := simplex_radius_pos u hu0
      change triangleRadius (radialInversion u.val)≤M at hh
      rw [radialInversion_radius _ hr0.ne'] at hh
      have hu1 : triangleRadius u.val<δ := hu
      have hi : max M 1+1 < (triangleRadius u.val)⁻¹ := by
        have hpos : 0<max M 1+1 := by linarith [le_max_right M 1]
        exact (lt_inv_comm₀ hpos hr0).mpr hu1
      linarith [le_max_left M 1]
  · let U := {u : triangleSimplex | u.val≠0}
    have ho : IsOpen U := isOpen_ne.preimage continuous_subtype_val
    have hR : ContinuousOn (fun u : triangleSimplex => radialInversion u.val) U := by
      intro u hu
      have hh := simplex_radius_pos u hu
      have h1 : ContinuousAt (fun u : triangleSimplex => u.val.1) u := continuous_fst.comp continuous_subtype_val |>.continuousAt
      have h2 : ContinuousAt (fun u : triangleSimplex => u.val.2) u := continuous_snd.comp continuous_subtype_val |>.continuousAt
      have hr := h1.add h2
      exact ((h1.div (hr.pow 2) (pow_ne_zero _ hh.ne')).prodMk
        (h2.div (hr.pow 2) (pow_ne_zero _ hh.ne'))).continuousWithinAt
    have hg : ContinuousOn exteriorTriangleParam U := by
      apply (OnePoint.continuous_coe.comp_continuousOn hR).congr
      intro u hu
      simp [exteriorTriangleParam,show u.val≠0 from hu]
    exact hg.continuousAt (ho.mem_nhds hp)

def exteriorTriangleHomeo : triangleSimplex ≃ₜ exteriorTriangle := by
  let f : triangleSimplex → exteriorTriangle := fun p => ⟨exteriorTriangleParam p,by
    by_cases hp : p.val=0
    · exact Or.inr (by simp [exteriorTriangleParam,hp])
    · exact Or.inl ⟨radialInversion p.val,radialInversion_mem_exterior p hp,by simp [exteriorTriangleParam,hp]⟩⟩
  have hf : Continuous f := exteriorTriangleParam_cont.subtype_mk _
  have hi : Function.Injective f := by
    intro p q h
    have he := congrArg (fun z : exteriorTriangle => z.val) h
    by_cases hp : p.val=0 <;> by_cases hq : q.val=0
    · exact Subtype.ext (hp.trans hq.symm)
    · simp [f,exteriorTriangleParam,hp,hq] at he
    · simp [f,exteriorTriangleParam,hp,hq] at he
    · have hh : radialInversion p.val=radialInversion q.val := OnePoint.coe_injective (by simpa [f,exteriorTriangleParam,hp,hq] using he)
      exact Subtype.ext (by rw [← radialInversion_involutive _ (simplex_radius_pos p hp).ne',hh,
        radialInversion_involutive _ (simplex_radius_pos q hq).ne'])
  have hsur : Function.Surjective f := by
    rintro ⟨z,hz⟩
    rcases hz with ⟨p,hp,rfl⟩|hz
    · let P : exteriorQuadrant := ⟨p,hp⟩
      have hn : triangleRadius p≠0 := (lt_of_lt_of_le zero_lt_one hp.2.2).ne'
      let x : triangleSimplex := ⟨radialInversion p,radialInversion_mem_simplex P⟩
      have hx : x.val≠0 := by
        intro hh
        have he := radialInversion_radius p hn
        change radialInversion p=0 at hh
        rw [hh] at he
        exact (inv_ne_zero hn) (by simpa [triangleRadius] using he.symm)
      exact ⟨x,Subtype.ext (by simp [f,exteriorTriangleParam,hx,x,radialInversion_involutive p hn])⟩
    · have hz' : z=OnePoint.infty := hz
      subst z
      exact ⟨⟨0,by norm_num [triangleSimplex]⟩,Subtype.ext (by simp [f,exteriorTriangleParam])⟩
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  exact (hf.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hsur

#print axioms exteriorTriangleHomeo
end ThomasYauInner
