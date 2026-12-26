import K3DeformProjectionRegular
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauK3IFT
namespace ThomasYauDeform

theorem complex_scalar_C1_of_real_C1 (f : H→ℂ) (U : Set H) (hU : IsOpen U)
    (hr : ContDiffOn ℝ 1 f U) (hc : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ 1 f U := by
  rw [show (1:WithTop ℕ∞)=0+1 from rfl,contDiffOn_succ_iff_fderiv_of_isOpen hU]
  refine ⟨hc,by simp,contDiffOn_zero.mpr ?_⟩
  have hreal := hr.continuousOn_fderiv_of_isOpen hU (by norm_num)
  let R : (H→L[ℂ]ℂ)→(H→L[ℝ]ℂ) := ContinuousLinearMap.restrictScalars ℝ
  have hEmb : IsEmbedding R := ContinuousLinearMap.isEmbedding_restrictScalars ℝ
  apply hEmb.continuousOn_iff.mpr
  apply hreal.congr
  intro x hx
  exact (((hc x hx).differentiableAt (hU.mem_nhds hx)).fderiv_restrictScalars ℝ).symm

theorem actual_base_coordinate_complex_C1 (k : ℂ) (hk : k≠0) (a : DeformedPacket k) :
    ContDiffOn ℂ 1 (packetBaseCoord a.p ∘ a.φ.symm) a.φ.target := by
  have hOld : ContDiffOn ℂ ∞ (packetBaseCoord a.p) a.p.B :=
    T.contDiff.comp_contDiffOn a.p.smoothι
  have hOldR : ContDiffOn ℝ 1 (packetBaseCoord a.p) a.p.B :=
    (hOld.restrict_scalars ℝ).of_le (by simp)
  have hReal := hOldR.comp a.backwardC1 (fun y hy=>a.sourceB (a.φ.map_target hy))
  exact complex_scalar_C1_of_real_C1 _ _ a.φ.open_target hReal (actual_base_coordinate_holomorphic k hk a)

-- The original projection has a genuine local complex C1 product chart
-- at every actual noncritical point in the new atlas.
theorem actual_regular_fibre_product_chart (k : ℂ) (hk : k≠0) (a : DeformedPacket k)
    (y : H) (hy : y∈a.φ.target)
    (hcrit : (packetBaseCoord a.p (a.φ.symm y))^12≠1) :
    ∃ e : PartialHomeomorph H H,
      y∈e.source ∧ e.source⊆a.φ.target ∧
      (∀ x, (e x).1=packetBaseCoord a.p (a.φ.symm x)) ∧
      ContDiffOn ℂ 1 e e.source ∧ ContDiffOn ℂ 1 e.symm e.target := by
  let L := fderiv ℂ (packetBaseCoord a.p ∘ a.φ.symm) y
  obtain ⟨M,hM⟩ := base_marker L (actual_new_base_regular k hk a y hy hcrit)
  let f : H→H := fun x=>(packetBaseCoord a.p (a.φ.symm x),M x)
  have hf : ContDiffOn ℂ 1 f a.φ.target := (actual_base_coordinate_complex_C1 k hk a).prodMk M.contDiff.contDiffOn
  have hd : HasFDerivAt f (L.prod M) y := by
    exact ((actual_base_coordinate_holomorphic k hk a y hy).differentiableAt
      (a.φ.open_target.mem_nhds hy)).hasFDerivAt.prodMk M.hasFDerivAt
  let A := (LinearEquiv.ofBijective (L.prod M).toLinearMap ⟨hM,LinearMap.surjective_of_injective hM⟩).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap=L.prod M := by apply ContinuousLinearMap.ext; intro u; rfl
  have hstrict := (hf.contDiffAt (a.φ.open_target.mem_nhds hy)).hasStrictFDerivAt' hd (by norm_num)
  rw [←hA] at hstrict
  let e₀ := hstrict.toPartialHomeomorph f
  have hsrc : y∈e₀.source := hstrict.mem_toPartialHomeomorph_source
  have hcoe : (e₀:H→H)=f := hstrict.toPartialHomeomorph_coe
  have hD := hf.continuousOn_fderiv_of_isOpen a.φ.open_target (by norm_num)
  have hnear : {x : H | ∃ D : H ≃L[ℂ] H, D.toContinuousLinearMap=fderiv ℂ f x}∈𝓝 y := by
    have hN := A.nhds
    rw [hA,←hd.fderiv] at hN
    exact (hD.continuousAt (a.φ.open_target.mem_nhds hy)).preimage_mem_nhds hN
  obtain ⟨S,hS,ho,hyS⟩ := mem_nhds_iff.mp hnear
  let e := e₀.restrOpen (S∩a.φ.target) (ho.inter a.φ.open_target)
  have hey : y∈e.source := ⟨hsrc,hyS,hy⟩
  have heB : e.source⊆a.φ.target := fun _ hx=>hx.2.2
  have he : (e:H→H)=f := hcoe
  refine ⟨e,hey,heB,fun x=>by rw [he],by rw [he]; exact hf.mono heB,?_⟩
  intro z hz
  have hx := e.map_target hz
  obtain ⟨D,hD'⟩ := hS hx.2.1
  have hd' : HasFDerivAt e D.toContinuousLinearMap (e.symm z) := by
    rw [he,hD']
    exact ((hf.contDiffAt (a.φ.open_target.mem_nhds (heB hx))).differentiableAt (by norm_num)).hasFDerivAt
  have hsm : ContDiffAt ℂ 1 e (e.symm z) := by
    rw [he]
    exact hf.contDiffAt (a.φ.open_target.mem_nhds (heB hx))
  exact (e.contDiffAt_symm hz hd' hsm).contDiffWithinAt

#print axioms actual_regular_fibre_product_chart
end ThomasYauDeform
