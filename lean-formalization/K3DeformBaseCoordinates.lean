import K3DeformBaseSubmersion
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauResidueTransition
namespace ThomasYauDeform

theorem base_marker (L : H→L[ℂ]ℂ) (hL : Surjective L) :
    ∃ M : H→L[ℂ]ℂ, Injective (L.prod M) := by
  by_cases h : L (1,0)=0
  · have hb : L (0,1)≠0 := by
      intro hb
      obtain ⟨u,hu⟩ := hL 1
      rw [pair_linear_scalar_expand,h,hb] at hu
      simp at hu
    refine ⟨ContinuousLinearMap.fst ℂ ℂ ℂ,?_⟩
    intro u v huv
    have h₁ : L u=L v := congrArg Prod.fst huv
    have h₂ : u.1=v.1 := congrArg Prod.snd huv
    rw [pair_linear_scalar_expand,pair_linear_scalar_expand L v,h] at h₁
    simp only [mul_zero,zero_add] at h₁
    exact Prod.ext h₂ (mul_right_cancel₀ hb h₁)
  · refine ⟨ContinuousLinearMap.snd ℂ ℂ ℂ,?_⟩
    intro u v huv
    have h₁ : L u=L v := congrArg Prod.fst huv
    have h₂ : u.2=v.2 := by
      have h := congrArg (fun x : H=>x.2) huv
      exact h
    rw [pair_linear_scalar_expand,pair_linear_scalar_expand L v,h₂] at h₁
    exact Prod.ext (mul_right_cancel₀ h (add_right_cancel h₁)) h₂

-- The actual base coordinate itself is the first coordinate of a genuine
-- local holomorphic diffeomorphism; no new submersion assumption is made.
theorem actual_base_adapted_chart (p : Packet) (z : H) (hz : z∈p.B)
    (hn : density p.kind (packetBaseCoord p z)≠0) :
    ∃ e : PartialHomeomorph H H,
      z∈e.source ∧ e.source⊆p.B ∧
      (∀ x, (e x).1=packetBaseCoord p x) ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target := by
  let L := packetBaseD p z
  obtain ⟨M,hM⟩ := base_marker L (actual_packet_base_submersion p z hz hn)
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

#print axioms actual_base_adapted_chart
end ThomasYauDeform
