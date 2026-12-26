import K3DeformGeneralAtlas
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
namespace ThomasYauDeform

-- Real and complex derivatives of a genuine local diffeomorphism
-- must be inverses, by differentiating its actual inverse identity.
theorem inverse_derivative_left {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (e : PartialHomeomorph E E) (x : E) (hx : x∈e.source)
    (h₁ : DifferentiableAt 𝕜 e x) (h₂ : DifferentiableAt 𝕜 e.symm (e x)) (u : E) :
    fderiv 𝕜 e.symm (e x) (fderiv 𝕜 e x u)=u := by
  have hEq : (e.symm:E→E) ∘ e =ᶠ[𝓝 x] id := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    exact e.left_inv hy
  have hd := ((h₂.hasFDerivAt.comp x h₁.hasFDerivAt).congr_of_eventuallyEq hEq.symm).unique (hasFDerivAt_id x)
  exact congrArg (fun D : E→L[𝕜]E=>D u) hd

structure DeformedPacket (k : ℂ) where
  p : Packet
  φ : PartialHomeomorph H H
  sourceB : φ.source⊆p.B
  forwardC1 : ContDiffOn ℝ 1 φ φ.source
  backwardC1 : ContDiffOn ℝ 1 φ.symm φ.target
  scale : H→ℂ
  scale_ne : ∀ x∈φ.source, scale x≠0
  normal : ∀ x∈φ.source, ∀ u v : H,
    deformedOmega k p x u v=scale x*wedge (fderiv ℝ φ x u) (fderiv ℝ φ x v)

namespace DeformedPacket
def chart (a : DeformedPacket k) : PartialHomeomorph ThomasYauCompact.Model H := a.p.chart ≫ₕ a.φ
end DeformedPacket

theorem finite_packet_normal (k : ℂ) (hk : k≠0) (p : Packet) (hp : p.kind=Kind.W ∨ p.kind=Kind.Y)
    (z : H) (hz : z∈p.B) (hr : Surjective (packetBaseD p z)) :
    ∃ a : DeformedPacket k, a.p=p ∧ z∈a.φ.source := by
  obtain ⟨e,he,hB,hf,hs,ht⟩ := base_adapted_chart_of_surjective p z hz hr
  obtain ⟨g,hg,hgB,hgf,hgs,hgt,hw⟩ := actual_finite_density_normalization k hk p hp e hB hf hs ht
    (e z) (e.map_source he)
  let G := e ≫ₕ g
  have hsource : G.source⊆p.B := fun x hx=>hB hx.1
  have hG : (G:H→H)=g∘e := rfl
  have hGt : (G.symm:H→H)=e.symm∘g.symm := rfl
  have hsR := hs.restrict_scalars ℝ
  have htR := ht.restrict_scalars ℝ
  have hG1 : ContDiffOn ℝ 1 G G.source :=
    hgs.comp ((hsR.of_le (by simp)).mono fun _ hx=>hx.1) (fun _ hx=>hx.2)
  have hGt1 : ContDiffOn ℝ 1 G.symm G.target :=
    (htR.of_le (by simp)).comp (hgt.mono fun _ hx=>hx.1) (fun _ hx=>hx.2)
  let a : DeformedPacket k := {
    p := p, φ := G, sourceB := hsource, forwardC1 := hG1, backwardC1 := hGt1,
    scale := fun _=>1, scale_ne := fun _ _=>one_ne_zero,
    normal := by
      intro x hx u v
      have hE := (hs.contDiffAt (e.open_source.mem_nhds hx.1)).differentiableAt (by simp)
      have hEi := (ht.contDiffAt (e.open_target.mem_nhds (e.map_source hx.1))).differentiableAt (by simp)
      have hGd := (hgs.contDiffAt (g.open_source.mem_nhds hx.2)).differentiableAt (by norm_num)
      have hcomp := hGd.hasFDerivAt.comp x (hE.hasFDerivAt.restrictScalars ℝ)
      have hD : fderiv ℝ G x=(fderiv ℝ g (e x)).comp ((fderiv ℂ e x).restrictScalars ℝ) := by
        rw [hG]; exact hcomp.fderiv
      have hh := hw (e x) hx.2 (fderiv ℂ e x u) (fderiv ℂ e x v)
      rw [e.left_inv hx.1] at hh
      rw [inverse_derivative_left e x hx.1 hE hEi u,inverse_derivative_left e x hx.1 hE hEi v] at hh
      rw [hD,one_mul]
      exact hh }
  exact ⟨a,rfl,⟨he,hg⟩⟩

theorem zero_density_packet_normal (k : ℂ) (hk : k≠0) (p : Packet) (z : H)
    (U : Set H) (hU : IsOpen U) (hz : z∈U) (hB : U⊆p.B)
    (hzero : ∀ x∈U, ∀ u v, deformedOmega k p x u v=packetOmega k p x u v) :
    ∃ a : DeformedPacket k, a.p=p ∧ z∈a.φ.source := by
  let G := (PartialHomeomorph.refl H).restrOpen U hU
  have hs : G.source=U := by ext x; simp [G]
  have ht : G.target=U := by ext x; simp [G]
  have hG : (G:H→H)=id := rfl
  have hGi : (G.symm:H→H)=id := rfl
  let a : DeformedPacket k := {
    p:=p, φ:=G, sourceB:=by rw [hs]; exact hB,
    forwardC1:=by rw [hG]; exact contDiff_id.contDiffOn,
    backwardC1:=by rw [hGi]; exact contDiff_id.contDiffOn,
    scale:=coefficient k p,
    scale_ne:=fun x hx=>coefficient_ne_zero k hk p x (hB (hs ▸ hx)),
    normal:=by
      intro x hx u v
      rw [hs] at hx
      rw [hzero x hx,packetOmega_coefficient,hG,fderiv_id]
      rfl }
  exact ⟨a,rfl,hs.symm ▸ hz⟩

theorem finite_packet_cover_normal (k : ℂ) (hk : k≠0) (p : Packet)
    (hp : p.kind=Kind.W ∨ p.kind=Kind.Y) (z : H) (hz : z∈p.B) :
    ∃ a : DeformedPacket k, a.p=p ∧ z∈a.φ.source := by
  by_cases hr : Surjective (packetBaseD p z)
  · exact finite_packet_normal k hk p hp z hz hr
  · obtain ⟨U,hU,hzU,hUB,h⟩ := actual_critical_neighbourhood_complex k p z hz hr
    exact zero_density_packet_normal k hk p z U hU hzU hUB (fun x hx=>(h x hx).2)

#print axioms finite_packet_cover_normal
end ThomasYauDeform
