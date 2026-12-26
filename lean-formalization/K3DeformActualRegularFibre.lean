import K3DeformRegularFibreChart
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact
open ThomasYauK3Projection
namespace ThomasYauDeform

theorem finite_coordinate_projection (m : Model) (j : Kind) (hj : m∈domain j)
    (hf : j=Kind.W ∨ j=Kind.Y) :
    projection m=((coord j ⟨m,hj⟩).val.1 : OnePoint ℂ) := by
  cases j
  · exact projection_W_chart ⟨m,hj⟩
  · exact projection_Y_chart ⟨m,hj⟩
  · simp at hf
  · simp at hf

theorem packet_finite_coordinate_projection (p : Packet) (z : H) (hz : z∈p.B)
    (hf : p.kind=Kind.W ∨ p.kind=Kind.Y) :
    projection (p.chart.symm z)=(packetBaseCoord p z:OnePoint ℂ) := by
  have h := finite_coordinate_projection (p.chart.symm z) p.kind
    (p.A_domain (p.chart.map_target hz)) hf
  rw [p.chart_inv_coord z hz] at h
  exact h

theorem finite_deformed_chart_projection (k : ℂ) (a : DeformedPacket k)
    (hf : a.p.kind=Kind.W ∨ a.p.kind=Kind.Y) (y : H) (hy : y∈a.φ.target) :
    projection (a.chart.symm y)=(packetBaseCoord a.p (a.φ.symm y):OnePoint ℂ) := by
  change projection (a.p.chart.symm (a.φ.symm y))=_
  exact packet_finite_coordinate_projection a.p (a.φ.symm y)
    (a.sourceB (a.φ.map_target hy)) hf

-- Every actual point of each fixed noncritical finite fibre has
-- genuine ambient complex C1 coordinates flattening precisely that
-- fibre, not a model of a different torus.
theorem actual_fixed_regular_fibre_chart (k : ℂ) (hk : k≠0) (m : Model) (t : ℂ)
    (hm : projection m=(t:OnePoint ℂ)) (ht : t^12≠1) :
    ∃ (a : DeformedPacket k) (e : PartialHomeomorph H H),
      m∈(a.chart ≫ₕ e).source ∧ e.source⊆a.φ.target ∧
      ContDiffOn ℂ 1 e e.source ∧ ContDiffOn ℂ 1 e.symm e.target ∧
      ∀ n∈(a.chart ≫ₕ e).source,
        (projection n=(t:OnePoint ℂ) ↔ ((a.chart ≫ₕ e) n).1=t) := by
  obtain ⟨j,hj,hjm⟩ := finite_projection_packet_kind m t hm
  obtain ⟨p,hp,hpj⟩ := packet_of_kind m j hjm
  have hpKind : p.kind=Kind.W ∨ p.kind=Kind.Y := hpj.symm ▸ hj
  have hmA : m∈p.A := hp ▸ p.centerA
  have hz : p.chart m∈p.B := p.chart.map_source hmA
  obtain ⟨a,ha,haz⟩ := finite_packet_cover_normal k hk p hpKind (p.chart m) hz
  have hKind : a.p.kind=Kind.W ∨ a.p.kind=Kind.Y := ha.symm ▸ hpKind
  have hmS : m∈a.chart.source := by
    change m∈a.p.A ∧ a.p.chart m∈a.φ.source
    rw [ha]
    exact ⟨hmA,haz⟩
  let y := a.chart m
  have hy : y∈a.φ.target := by
    have hy' := a.chart.map_source hmS
    exact hy'.1
  have hproj := finite_deformed_chart_projection k a hKind y hy
  rw [show a.chart.symm y=m from a.chart.left_inv hmS,hm] at hproj
  have heq : packetBaseCoord a.p (a.φ.symm y)=t := (OnePoint.coe_injective hproj).symm
  obtain ⟨e,hey,heB,hef,hes,het⟩ := actual_regular_fibre_product_chart k hk a y hy (by rwa [heq])
  refine ⟨a,e,⟨hmS,hey⟩,heB,hes,het,?_⟩
  intro n hn
  have hnS : n∈a.chart.source := hn.1
  have hnY : a.chart n∈a.φ.target := heB hn.2
  have h := finite_deformed_chart_projection k a hKind (a.chart n) hnY
  rw [a.chart.left_inv hnS,←hef] at h
  change projection n=(t:OnePoint ℂ) ↔ (e (a.chart n)).1=t
  rw [h]
  exact OnePoint.coe_eq_coe

#print axioms actual_fixed_regular_fibre_chart
end ThomasYauDeform
