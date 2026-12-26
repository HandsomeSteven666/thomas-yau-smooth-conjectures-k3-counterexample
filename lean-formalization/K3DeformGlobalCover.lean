import K3DeformPacketCharts
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology Metric ThomasYauAtlas ThomasYauResidueTransition ThomasYauCuspChart
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauK3Projection
namespace ThomasYauDeform

-- Choose the actual packet of any specified kind, not an arbitrary
-- packet whose kind might obscure the finite/infinity decomposition.
theorem packet_of_kind (m : Model) (j : Kind) (hj : m∈domain j) :
    ∃ p : Packet, p.center=m ∧ p.kind=j := by
  let q := coord j ⟨m,hj⟩
  have hs : ∃ (S : Set E) (B : Set H) (ψ : E→H) (ι : H→E),
    IsOpen S ∧ q.val∈S ∧ IsOpen B ∧ (0:H)∈B ∧
      ContDiff ℂ ∞ ψ ∧ ContDiffOn ℂ ∞ ι B ∧
      (∀ x∈S, equation j x=0 → ψ x∈B ∧ ι (ψ x)=x) ∧
      (∀ z∈B, ι z∈S ∧ equation j (ι z)=0 ∧ ψ (ι z)=z) ∧ ψ q.val=0 := by
    cases j
    · exact W_smooth_zero_slice q.val q.property
    · exact Y_smooth_zero_slice q.val q.property
    · exact W_smooth_zero_slice q.val q.property
    · exact Y_smooth_zero_slice q.val q.property
  obtain ⟨S,B,ψ,ι,hS,hq,hB,hB0,hψ,hι,hf,hb,_⟩ := hs
  exact ⟨⟨j,m,hj,S,B,ψ,ι,hS,hq,hB,hB0,hψ,hι,hf,hb⟩,rfl,rfl⟩

theorem finite_projection_packet_kind (m : Model) (t : ℂ) (ht : projection m=(t:OnePoint ℂ)) :
    ∃ j : Kind, (j=Kind.W ∨ j=Kind.Y) ∧ m∈domain j := by
  revert ht
  refine Quot.inductionOn m ?_
  intro a ha
  have h : side a=false ∨ base a≠0 := by
    cases a with
    | inl a => exact Or.inl rfl
    | inr a =>
      right
      intro h
      change a.val.1=0 at h
      change invBase a.val.1=(t:OnePoint ℂ) at ha
      rw [h] at ha
      simp [invBase] at ha
  rcases finiteBase_covered a h with h|h
  · exact ⟨.W,Or.inl rfl,h⟩
  · exact ⟨.Y,Or.inr rfl,h⟩

theorem infinity_coord_zero (m : Model) (j : Kind) (hj : m∈domain j)
    (h : projection m=OnePoint.infty) :
    (j=Kind.IW ∨ j=Kind.IY) ∧ (coord j ⟨m,hj⟩).val.1=0 := by
  cases j
  · have hh := projection_W_chart ⟨m,hj⟩
    rw [h] at hh
    exact (OnePoint.infty_ne_coe _ hh).elim
  · have hh := projection_Y_chart ⟨m,hj⟩
    rw [h] at hh
    exact (OnePoint.infty_ne_coe _ hh).elim
  · refine ⟨Or.inl rfl,?_⟩
    have hh := projection_infinity_W_chart ⟨m,hj⟩
    change _=invBase (coord Kind.IW ⟨m,hj⟩).val.1 at hh
    rw [h] at hh
    by_cases hn : (coord Kind.IW ⟨m,hj⟩).val.1=0
    · exact hn
    · simp [invBase,hn] at hh
  · refine ⟨Or.inr rfl,?_⟩
    have hh := projection_infinity_Y_chart ⟨m,hj⟩
    change _=invBase (coord Kind.IY ⟨m,hj⟩).val.1 at hh
    rw [h] at hh
    by_cases hn : (coord Kind.IY ⟨m,hj⟩).val.1=0
    · exact hn
    · simp [invBase,hn] at hh

theorem infinity_packet_base_zero (p : Packet) (z : H) (hz : z∈p.B)
    (h : projection (p.chart.symm z)=OnePoint.infty) :
    (p.kind=Kind.IW ∨ p.kind=Kind.IY) ∧ packetBaseCoord p z=0 := by
  have hm := p.A_domain (p.chart.map_target hz)
  have hh := infinity_coord_zero (p.chart.symm z) p.kind hm h
  rw [p.chart_inv_coord z hz] at hh
  exact hh

theorem infinity_packet_normal (k : ℂ) (hk : k≠0) (p : Packet) (z : H) (hz : z∈p.B)
    (hp : p.kind=Kind.IW ∨ p.kind=Kind.IY) (h0 : packetBaseCoord p z=0) :
    ∃ a : DeformedPacket k, a.p=p ∧ z∈a.φ.source := by
  let U : Set H := p.B∩packetBaseCoord p ⁻¹' ball (0:ℂ) 1
  have hpcont : ContinuousOn (packetBaseCoord p) p.B := T.continuous.comp_continuousOn p.smoothι.continuousOn
  have hU : IsOpen U := hpcont.isOpen_inter_preimage p.openB isOpen_ball
  have hzU : z∈U := ⟨hz,by change packetBaseCoord p z∈ball 0 1; rw [h0]; exact mem_ball_self (by norm_num)⟩
  apply zero_density_packet_normal k hk p z U hU hzU inter_subset_left
  intro x hx u v
  have hnorm : ‖packetBaseCoord p x‖<1 := by simpa [Metric.mem_ball,dist_eq_norm] using hx.2
  have hd : density p.kind (packetBaseCoord p x)=0 := by
    rcases hp with h|h <;> rw [h] <;> exact rhoInv_zero_near_zero _ hnorm
  unfold deformedOmega
  rw [packetBeta_formula,hd]
  simp

theorem deformed_packet_global_cover (k : ℂ) (hk : k≠0) (m : Model) :
    ∃ a : DeformedPacket k, m∈a.chart.source := by
  cases h : projection m using OnePoint.rec with
  | infty =>
    obtain ⟨p,hp⟩ := packet_cover m
    have hm : m∈p.A := hp ▸ p.centerA
    let z := p.chart m
    have hz : z∈p.B := p.chart.map_source hm
    have hproj : projection (p.chart.symm z)=OnePoint.infty := by
      change projection (p.chart.symm (p.chart m))=OnePoint.infty
      rwa [p.chart.left_inv hm]
    obtain ⟨hj,h0⟩ := infinity_packet_base_zero p z hz hproj
    obtain ⟨a,ha,haz⟩ := infinity_packet_normal k hk p z hz hj h0
    exact ⟨a,by change m∈a.p.A ∧ a.p.chart m∈a.φ.source; rw [ha]; exact ⟨hm,haz⟩⟩
  | coe t =>
    obtain ⟨j,hj,hjm⟩ := finite_projection_packet_kind m t h
    obtain ⟨p,hp,hpj⟩ := packet_of_kind m j hjm
    have hm : m∈p.A := hp ▸ p.centerA
    have hz : p.chart m∈p.B := p.chart.map_source hm
    obtain ⟨a,ha,haz⟩ := finite_packet_cover_normal k hk p (hpj.symm ▸ hj) (p.chart m) hz
    exact ⟨a,by change m∈a.p.A ∧ a.p.chart m∈a.φ.source; rw [ha]; exact ⟨hm,haz⟩⟩

#print axioms deformed_packet_global_cover
end ThomasYauDeform
