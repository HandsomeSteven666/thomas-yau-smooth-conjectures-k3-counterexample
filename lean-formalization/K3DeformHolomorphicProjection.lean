import K3DeformAtlasActualI
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauAtlas ThomasYauCuspChart ThomasYauCompact ThomasYauK3IFT
namespace ThomasYauDeform

theorem real_scalar_complex_of_I (D : H→L[ℝ]ℂ)
    (hI : ∀ u, D (Complex.I • u)=Complex.I*D u) :
    ∃ L : H→L[ℂ]ℂ, L.restrictScalars ℝ=D := by
  have hsmul (a : ℂ) (u : H) : D (a • u)=a • D u := by
    have he : a = (a.re:ℂ)+(a.im:ℂ)*Complex.I := (Complex.re_add_im a).symm
    conv_lhs => rw [he,add_smul,mul_smul]
    conv_rhs => rw [he,add_smul,mul_smul]
    change D (a.re • u+a.im • (Complex.I • u))=a.re • D u+a.im • (Complex.I • D u)
    rw [map_add,map_smul,map_smul,hI]
    rfl
  let L : H→L[ℂ]ℂ :=
    { toLinearMap := {
        toFun := D
        map_add' := D.map_add
        map_smul' := hsmul }
      cont := D.continuous }
  refine ⟨L,?_⟩
  apply ContinuousLinearMap.ext
  intro x
  rfl

theorem actual_chart_inverse_intertwines_I (k : ℂ) (hk : k≠0) (a : DeformedPacket k)
    (y : H) (hy : y∈a.φ.target) (u : H) :
    fderiv ℝ a.φ.symm y (Complex.I • u)=
      packetI k a.p (a.φ.symm y) (fderiv ℝ a.φ.symm y u) := by
  let x := a.φ.symm y
  have hx : x∈a.φ.source := a.φ.map_target hy
  have hA := (a.forwardC1.contDiffAt (a.φ.open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hB := (a.backwardC1.contDiffAt (a.φ.open_target.mem_nhds hy)).differentiableAt (by norm_num)
  have hyEq : a.φ x=y := a.φ.right_inv hy
  have hA' : DifferentiableAt ℝ a.φ (a.φ.symm y) := hA
  have hB' : DifferentiableAt ℝ a.φ.symm (a.φ x) := by rwa [hyEq]
  have hright (v : H) : fderiv ℝ a.φ x (fderiv ℝ a.φ.symm y v)=v :=
    inverse_derivative_left a.φ.symm y hy hB hA' v
  have hleft (v : H) : fderiv ℝ a.φ.symm y (fderiv ℝ a.φ x v)=v := by
    have h := inverse_derivative_left a.φ x hx hA hB' v
    rwa [hyEq] at h
  have h := actual_new_chart_integrates_packetI k hk a x hx (fderiv ℝ a.φ.symm y u)
  rw [hright] at h
  have hh := congrArg (fderiv ℝ a.φ.symm y) h
  rw [hleft] at hh
  exact hh.symm

-- The original base coordinate is holomorphic in each new chart:
-- its real differential is complex linear by the exact packetI bridge.
theorem actual_base_coordinate_holomorphic (k : ℂ) (hk : k≠0) (a : DeformedPacket k) :
    DifferentiableOn ℂ (packetBaseCoord a.p ∘ a.φ.symm) a.φ.target := by
  intro y hy
  let x := a.φ.symm y
  have hx : x∈a.φ.source := a.φ.map_target hy
  have hxB := a.sourceB hx
  have hB := (a.backwardC1.contDiffAt (a.φ.open_target.mem_nhds hy)).differentiableAt (by norm_num)
  have hι := (a.p.smoothι.contDiffAt (a.p.openB.mem_nhds hxB)).differentiableAt (by simp)
  have hbase : HasFDerivAt (packetBaseCoord a.p) (packetBaseD a.p x) x :=
    T.hasFDerivAt.comp x hι.hasFDerivAt
  have hD := (hbase.restrictScalars ℝ).comp y hB.hasFDerivAt
  let D : H→L[ℝ]ℂ := ((packetBaseD a.p x).restrictScalars ℝ).comp (fderiv ℝ a.φ.symm y)
  have hI (u : H) : D (Complex.I • u)=Complex.I*D u := by
    change packetBaseD a.p x (fderiv ℝ a.φ.symm y (Complex.I • u))=
      Complex.I*packetBaseD a.p x (fderiv ℝ a.φ.symm y u)
    rw [actual_chart_inverse_intertwines_I k hk a y hy u]
    exact packetI_base_complex k a.p x _
  obtain ⟨L,hL⟩ := real_scalar_complex_of_I D hI
  have hReal : HasFDerivAt (packetBaseCoord a.p ∘ a.φ.symm) D y := hD
  exact (hasFDerivAt_of_restrictScalars ℝ hReal hL).differentiableAt.differentiableWithinAt

#print axioms actual_base_coordinate_holomorphic
end ThomasYauDeform
