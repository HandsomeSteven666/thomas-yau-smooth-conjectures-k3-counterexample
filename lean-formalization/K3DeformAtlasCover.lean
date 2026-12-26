import K3DeformComplexTransitions
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform
theorem base_adapted_chart_of_surjective (p : Packet) (z : H) (hz : z∈p.B)
    (hn : Surjective (packetBaseD p z)) :
    ∃ e : PartialHomeomorph H H,
      z∈e.source ∧ e.source⊆p.B ∧
      (∀ x, (e x).1=packetBaseCoord p x) ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target := by
  let L := packetBaseD p z
  obtain ⟨M,hM⟩ := base_marker L hn
  let f : H→H := fun x=>(packetBaseCoord p x,M x)
  have hT : ContDiffOn ℂ ∞ (packetBaseCoord p) p.B := T.contDiff.comp_contDiffOn p.smoothι
  have hf : ContDiffOn ℂ ∞ f p.B := hT.prodMk M.contDiff.contDiffOn
  have hd : HasFDerivAt f (L.prod M) z := by
    have hi := (p.smoothι.contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
    exact (T.hasFDerivAt.comp z hi.hasFDerivAt).prodMk M.hasFDerivAt
  let A := (LinearEquiv.ofBijective (L.prod M).toLinearMap ⟨hM,LinearMap.surjective_of_injective hM⟩).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap=L.prod M := by apply ContinuousLinearMap.ext; intro x; rfl
  have hstrict := (hf.contDiffAt (p.openB.mem_nhds hz)).hasStrictFDerivAt' hd (by simp)
  rw [←hA] at hstrict
  let e₀ := hstrict.toPartialHomeomorph f
  have hsrc : z∈e₀.source := hstrict.mem_toPartialHomeomorph_source
  have hcoe : (e₀:H→H)=f := hstrict.toPartialHomeomorph_coe
  have hD := hf.continuousOn_fderiv_of_isOpen p.openB (by simp)
  have hnear : {x : H | ∃ D : H ≃L[ℂ] H, D.toContinuousLinearMap=fderiv ℂ f x}∈𝓝 z := by
    have hN := A.nhds
    rw [hA,←hd.fderiv] at hN
    exact (hD.continuousAt (p.openB.mem_nhds hz)).preimage_mem_nhds hN
  obtain ⟨S,hS,ho,hzS⟩ := mem_nhds_iff.mp hnear
  let e := e₀.restrOpen (S∩p.B) (ho.inter p.openB)
  have hez : z∈e.source := ⟨hsrc,hzS,hz⟩
  have heB : e.source⊆p.B := fun _ h=>h.2.2
  have he : (e:H→H)=f := hcoe
  refine ⟨e,hez,heB,fun x=>by rw [he],by rw [he]; exact hf.mono heB,?_⟩
  intro y hy
  have hx := e.map_target hy
  obtain ⟨D,hD⟩ := hS hx.2.1
  have hd' : HasFDerivAt e D.toContinuousLinearMap (e.symm y) := by
    rw [he,hD]
    exact ((hf.contDiffAt (p.openB.mem_nhds (heB hx))).differentiableAt (by simp)).hasFDerivAt
  have hsm : ContDiffAt ℂ ∞ e (e.symm y) := by
    rw [he]
    exact hf.contDiffAt (p.openB.mem_nhds (heB hx))
  exact (e.contDiffAt_symm hy hd' hsm).contDiffWithinAt


theorem actual_deformed_local_normal_cover (k : ℂ) (hk : k≠0) (p : Packet)
    (z : H) (hz : z∈p.B) :
    (∃ U : Set H, IsOpen U ∧ z∈U ∧ U⊆p.B ∧
      ∀ x∈U, (∀ v : H, packetI k p x v=Complex.I • v) ∧
        (∀ u v : H, deformedOmega k p x u v=packetOmega k p x u v)) ∨
    (∃ e : PartialHomeomorph H H, z∈e.source ∧ e.source⊆p.B ∧
      (∀ x, (e x).1=packetBaseCoord p x) ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      ∃ c : H→ℂ, ContDiffOn ℂ ∞ c e.target ∧
        (∀ x∈e.target, c x≠0) ∧
        ∀ x∈e.target, ∀ u v : H,
          deformedOmega k p (e.symm x) (fderiv ℂ e.symm x u) (fderiv ℂ e.symm x v)=
            c x*wedge u v+((Real.sqrt 3*density p.kind x.1*area u.1 v.1:ℝ):ℂ)) := by
  by_cases h : Surjective (packetBaseD p z)
  · right
    obtain ⟨e,he,hB,hf,hs,ht⟩ := base_adapted_chart_of_surjective p z hz h
    exact ⟨e,he,hB,hf,hs,ht,adaptedCoefficient k p e,
      adaptedCoefficient_smooth k p e hB ht,
      fun x hx=>adaptedCoefficient_ne k hk p e hB hs ht x hx,
      fun x hx u v=>actual_adapted_deformed_form k p e hB hf hs ht x u v hx⟩
  · left
    exact actual_critical_neighbourhood_complex k p z hz h

#print axioms actual_deformed_local_normal_cover
end ThomasYauDeform
