import K3DeformHolomorphicProjection
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauK3IFT
namespace ThomasYauDeform

theorem actual_base_coordinate_real_deriv (k : ℂ) (a : DeformedPacket k)
    (y : H) (hy : y∈a.φ.target) :
    fderiv ℝ (packetBaseCoord a.p ∘ a.φ.symm) y =
      ((packetBaseD a.p (a.φ.symm y)).restrictScalars ℝ).comp (fderiv ℝ a.φ.symm y) := by
  let x := a.φ.symm y
  have hx : x∈a.φ.source := a.φ.map_target hy
  have hxB := a.sourceB hx
  have hB := (a.backwardC1.contDiffAt (a.φ.open_target.mem_nhds hy)).differentiableAt (by norm_num)
  have hι := (a.p.smoothι.contDiffAt (a.p.openB.mem_nhds hxB)).differentiableAt (by simp)
  have hbase : HasFDerivAt (packetBaseCoord a.p) (packetBaseD a.p x) x :=
    T.hasFDerivAt.comp x hι.hasFDerivAt
  exact ((hbase.restrictScalars ℝ).comp y hB.hasFDerivAt).fderiv

theorem actual_new_base_regular (k : ℂ) (hk : k≠0) (a : DeformedPacket k)
    (y : H) (hy : y∈a.φ.target)
    (hcrit : (packetBaseCoord a.p (a.φ.symm y))^12≠1) :
    Surjective (fderiv ℂ (packetBaseCoord a.p ∘ a.φ.symm) y) := by
  let x := a.φ.symm y
  have hx : x∈a.φ.source := a.φ.map_target hy
  have hA := (a.forwardC1.contDiffAt (a.φ.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hB := (a.backwardC1.contDiffAt (a.φ.open_target.mem_nhds hy)).differentiableAt (by norm_num)
  have hB' : DifferentiableAt ℝ a.φ.symm (a.φ x) := by rwa [a.φ.right_inv hy]
  have hleft (v : H) : fderiv ℝ a.φ.symm y (fderiv ℝ a.φ x v)=v := by
    have h := inverse_derivative_left a.φ x hx hA hB' v
    rwa [a.φ.right_inv hy] at h
  have hsurj := base_regular_of_not_critical_value a.p x (a.sourceB hx) hcrit
  have hd := ((actual_base_coordinate_holomorphic k hk a) y hy).differentiableAt
    (a.φ.open_target.mem_nhds hy)
  have he := hd.fderiv_restrictScalars ℝ
  rw [actual_base_coordinate_real_deriv k a y hy] at he
  intro t
  obtain ⟨v,hv⟩ := hsurj t
  refine ⟨fderiv ℝ a.φ x v,?_⟩
  have he' := congrArg (fun L : H→L[ℝ]ℂ=>L (fderiv ℝ a.φ x v)) he
  change packetBaseD a.p x (fderiv ℝ a.φ.symm y (fderiv ℝ a.φ x v))=
      fderiv ℂ (packetBaseCoord a.p ∘ a.φ.symm) y (fderiv ℝ a.φ x v) at he'
  rw [hleft,hv] at he'
  exact he'.symm

#print axioms actual_new_base_regular
end ThomasYauDeform
