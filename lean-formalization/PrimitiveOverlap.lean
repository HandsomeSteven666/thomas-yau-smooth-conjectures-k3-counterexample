import PrimitiveChart
open scoped Topology
noncomputable section
open Set Metric Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive
def chartOverlap {c : ℝ} (C D : PrimitiveChart c) : Set ℂ :=
  Subtype.val '' {z : C.target | (C.chart.symm z).val∈D.source}
theorem chartOverlap_open {c : ℝ} (C D : PrimitiveChart c) : IsOpen (chartOverlap C D) :=
  C.target_open.isOpenMap_subtype_val _ (D.source_open.preimage (continuous_subtype_val.comp C.chart.symm.continuous))
def transition {c : ℝ} (C D : PrimitiveChart c) (z : ℂ) : ℂ := D.coord (C.X z,C.Y z)
theorem overlap_info {c : ℝ} (C D : PrimitiveChart c) {z : ℂ} (hz : z∈chartOverlap C D) :
    ∃ h : z∈C.target, (C.chart.symm ⟨z,h⟩).val∈D.source := by
  rcases hz with ⟨w,hw,rfl⟩
  exact ⟨w.property,hw⟩
theorem transition_data {c : ℝ} (C D : PrimitiveChart c) {z : ℂ} (hz : z∈chartOverlap C D) :
    z∈C.target ∧ transition C D z∈D.target ∧
      D.X (transition C D z)=C.X z ∧ D.Y (transition C D z)=C.Y z ∧
      DifferentiableAt ℂ (transition C D) z := by
  obtain ⟨h,hD⟩ := overlap_info C D hz
  let p : C.source := C.chart.symm ⟨z,h⟩
  let q : D.source := ⟨p.val,hD⟩
  have hp : p.val.val=(C.X z,C.Y z) := C.coordinates ⟨z,h⟩
  have ht : transition C D z=(D.chart q).val := by
    change D.coord (C.X z,C.Y z)=(D.chart q).val
    rw [←hp]
    exact D.coord_eq q
  have hq : q.val.val=(D.X (D.chart q),D.Y (D.chart q)) := by
    simpa only [D.chart.symm_apply_apply] using D.coordinates (D.chart q)
  have hh : (C.X z,C.Y z)=(D.X (transition C D z),D.Y (transition C D z)) := by
    rw [ht,← hp]
    exact hq
  refine ⟨h,ht ▸ (D.chart q).property,?_,?_,?_⟩
  · exact (congrArg Prod.fst hh).symm
  · exact (congrArg Prod.snd hh).symm
  · have hd := D.coord_diff q
    change DifferentiableAt ℂ D.coord p.val.val at hd
    rw [hp] at hd
    exact hd.comp z ((C.dX z h).differentiableAt.prodMk (C.dY z h).differentiableAt)
theorem transition_derivative_X {c : ℝ} (C D : PrimitiveChart c) {z : ℂ} (hz : z∈chartOverlap C D) :
    D.dx (transition C D z)*deriv (transition C D) z=C.dx z := by
  obtain ⟨hC,hD,hX,hY,hd⟩ := transition_data C D hz
  have he : (D.X ∘ transition C D) =ᶠ[𝓝 z] C.X := by
    filter_upwards [(chartOverlap_open C D).mem_nhds hz] with w hw
    exact (transition_data C D hw).2.2.1
  have hcomp := (D.dX _ hD).comp z hd.hasDerivAt
  have hcomp' := hcomp.congr_of_eventuallyEq he.symm
  exact hcomp'.deriv.symm.trans (C.dX z hC).deriv
theorem primitive_overlap_deriv {c : ℝ} (C D : PrimitiveChart c) {z : ℂ} (hz : z∈chartOverlap C D) :
    HasDerivAt (fun w => C.F w-D.F (transition C D w)) 0 z := by
  obtain ⟨hC,hD,hX,hY,hd⟩ := transition_data C D hz
  have hcomp := (D.primitive _ hD).comp z hd.hasDerivAt
  have hs := (C.primitive z hC).sub hcomp
  have he : C.Y z*C.dx z-D.Y (transition C D z)*D.dx (transition C D z)*deriv (transition C D) z=0 := by
    rw [hY,mul_assoc,transition_derivative_X C D hz,sub_self]
  rw [he] at hs
  exact hs
theorem primitive_overlap_locally_constant {c : ℝ} (C D : PrimitiveChart c) {z : ℂ} (hz : z∈chartOverlap C D) :
    ∃ r : ℝ, 0<r ∧ Metric.ball z r ⊆ chartOverlap C D ∧
       ∀ w∈Metric.ball z r, C.F w-D.F (transition C D w)=C.F z-D.F (transition C D z) := by
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp (chartOverlap_open C D) z hz
  let f : ℂ→ℂ := fun w=>C.F w-D.F (transition C D w)
  have hf : DifferentiableOn ℂ f (Metric.ball z r) :=
    fun w hw => (primitive_overlap_deriv C D (hsub hw)).differentiableAt.differentiableWithinAt
  have hder : ∀ w∈Metric.ball z r, deriv f w=0 :=
    fun w hw => (primitive_overlap_deriv C D (hsub hw)).deriv
  refine ⟨r,hr,hsub,?_⟩
  exact isOpen_ball.eqOn_of_deriv_eq (convex_ball z r).isPreconnected hf (differentiableOn_const _)
    (fun w hw => by rw [hder w hw,deriv_const]) (Metric.mem_ball_self hr) rfl
#print axioms transition_data
#print axioms transition_derivative_X
#print axioms primitive_overlap_deriv
#print axioms primitive_overlap_locally_constant
end ThomasYauPrimitive
end
