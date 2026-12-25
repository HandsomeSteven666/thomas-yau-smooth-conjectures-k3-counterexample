import PrimitiveOverlap
import Mathlib.Topology.LocallyConstant.Basic
open scoped Topology
noncomputable section
open Set Filter
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def chartValue {c : ℝ} (C : PrimitiveChart c) (p : Curve c) : ℝ :=
  (C.F (C.coord p.val)).re
theorem chartCoord_mem {c : ℝ} (C : PrimitiveChart c) (p : Curve c) (hp : p∈C.source) :
    C.coord p.val∈C.target := by
  rw [C.coord_eq ⟨p,hp⟩]
  exact (C.chart ⟨p,hp⟩).property
theorem chartCoord_inv {c : ℝ} (C : PrimitiveChart c) (p : Curve c) (hp : p∈C.source) :
    (C.X (C.coord p.val),C.Y (C.coord p.val))=p.val := by
  rw [C.coord_eq ⟨p,hp⟩]
  have h := C.coordinates (C.chart ⟨p,hp⟩)
  rw [C.chart.symm_apply_apply] at h
  exact h.symm
theorem chartValue_continuousOn {c : ℝ} (C : PrimitiveChart c) : ContinuousOn (chartValue C) C.source := by
  intro p hp
  have hc : ContinuousAt (fun q : Curve c => C.coord q.val) p :=
    (C.coord_diff ⟨p,hp⟩).continuousAt.comp continuous_subtype_val.continuousAt
  have hF : ContinuousAt C.F (C.coord p.val) := (C.primitive _ (chartCoord_mem C p hp)).continuousAt
  have hcomp : ContinuousAt (fun q : Curve c => C.F (C.coord q.val)) p := hF.tendsto.comp hc.tendsto
  exact (Complex.continuous_re.continuousAt.comp hcomp).continuousWithinAt
theorem transition_coord {c : ℝ} (C D : PrimitiveChart c) (p : Curve c) (hp : p∈C.source) :
    transition C D (C.coord p.val)=D.coord p.val := by
  unfold transition
  rw [chartCoord_inv C p hp]
theorem primitive_values_local_difference {c : ℝ} (C D : PrimitiveChart c) (p : Curve c)
    (hC : p∈C.source) (hD : p∈D.source) :
    ∀ᶠ q in 𝓝 p, chartValue C q-chartValue D q=chartValue C p-chartValue D p := by
  let w := C.chart ⟨p,hC⟩
  have hw : w.val∈chartOverlap C D := by
    refine ⟨w,?_,rfl⟩
    change (C.chart.symm (C.chart ⟨p,hC⟩)).val∈D.source
    simpa using hD
  obtain ⟨r,hr,_,hball⟩ := primitive_overlap_locally_constant C D hw
  have hcoord : ContinuousAt (fun q : Curve c => C.coord q.val) p :=
    (C.coord_diff ⟨p,hC⟩).continuousAt.comp continuous_subtype_val.continuousAt
  have hmem : ∀ᶠ q in 𝓝 p, C.coord q.val∈Metric.ball w.val r := by
    apply hcoord.tendsto
    rw [C.coord_eq ⟨p,hC⟩]
    exact Metric.ball_mem_nhds _ hr
  filter_upwards [C.source_open.mem_nhds hC,hmem] with q hq hqw
  have he := hball _ hqw
  change C.F (C.coord q.val)-D.F (transition C D (C.coord q.val))=C.F w.val-D.F (transition C D w.val) at he
  have hw' : w.val=C.coord p.val := (C.coord_eq ⟨p,hC⟩).symm
  rw [hw',transition_coord C D q hq,transition_coord C D p hC] at he
  simpa only [chartValue,Complex.sub_re] using congrArg Complex.re he

theorem primitive_values_difference_connected {c : ℝ} (C D : PrimitiveChart c) (K : Set (Curve c))
    (hK : IsPreconnected K) (hCD : K⊆C.source∩D.source) (p q : Curve c) (hp : p∈K) (hq : q∈K) :
    chartValue C q-chartValue D q=chartValue C p-chartValue D p := by
  let f : K→ℝ := fun x => chartValue C x-chartValue D x
  letI : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp hK
  have hloc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro z
    have hz := primitive_values_local_difference C D z (hCD z.property).1 (hCD z.property).2
    exact continuous_subtype_val.continuousAt.tendsto.eventually hz
  exact hloc.apply_eq_of_preconnectedSpace ⟨q,hq⟩ ⟨p,hp⟩
theorem unit_Icc_preconnected (a b : unitInterval) : IsPreconnected (Icc a b) := by
  have he : (Icc a b : Set unitInterval) = (projIcc 0 1 zero_le_one) '' (Icc (a:ℝ) (b:ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨x.val, hx, projIcc_of_mem zero_le_one x.property⟩
    · rintro ⟨y,hy,rfl⟩
      have h01 : y∈Icc (0:ℝ) 1 := ⟨a.property.1.trans hy.1,hy.2.trans b.property.2⟩
      rw [projIcc_of_mem zero_le_one h01]
      exact hy
  rw [he]
  exact isPreconnected_Icc.image _ continuous_projIcc.continuousOn
theorem primitive_edge_choice_independent {c : ℝ} (C D : PrimitiveChart c)
    (γ : C(unitInterval,Curve c)) (a b : unitInterval) (hab : a≤b)
    (hC : γ '' Icc a b⊆C.source) (hD : γ '' Icc a b⊆D.source) :
    chartValue C (γ b)-chartValue C (γ a)=chartValue D (γ b)-chartValue D (γ a) := by
  have hcon : IsPreconnected (γ '' Icc a b) := (unit_Icc_preconnected a b).image γ γ.continuous.continuousOn
  have he := primitive_values_difference_connected C D _ hcon (fun p hp => ⟨hC hp,hD hp⟩)
    (γ a) (γ b) ⟨a,left_mem_Icc.mpr hab,rfl⟩ ⟨b,right_mem_Icc.mpr hab,rfl⟩
  linarith
theorem primitive_path_partition {c : ℝ} (hc : 0<c) (γ : C(unitInterval,Curve c)) :
    ∃ t : ℕ→unitInterval, t 0=0 ∧ Monotone t ∧
      (∃ n, ∀ m≥n,t m=1) ∧
      ∀ n, ∃ C : PrimitiveChart c, γ '' Icc (t n) (t (n+1))⊆C.source := by
  have ho (C : PrimitiveChart c) : IsOpen (γ ⁻¹' C.source) := C.source_open.preimage γ.continuous
  have hcov : univ⊆⋃ C : PrimitiveChart c, γ ⁻¹' C.source := by
    intro x _
    obtain ⟨C,hC⟩ := actual_primitive_chart_cover c hc (γ x)
    exact mem_iUnion.mpr ⟨C,hC⟩
  obtain ⟨t,ht,hm,he,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval ho hcov
  refine ⟨t,ht,hm,he,?_⟩
  intro n
  obtain ⟨C,hC⟩ := hs n
  exact ⟨C,Set.image_subset_iff.mpr hC⟩
theorem primitive_square_partition {c : ℝ} (hc : 0<c) (H : C(unitInterval×unitInterval,Curve c)) :
    ∃ t : ℕ→unitInterval, t 0=0 ∧ Monotone t ∧
      (∃ n, ∀ m≥n,t m=1) ∧
      ∀ n m, ∃ C : PrimitiveChart c,
        H '' (Icc (t n) (t (n+1)) ×ˢ Icc (t m) (t (m+1)))⊆C.source := by
  have ho (C : PrimitiveChart c) : IsOpen (H ⁻¹' C.source) := C.source_open.preimage H.continuous
  have hcov : univ⊆⋃ C : PrimitiveChart c, H ⁻¹' C.source := by
    intro x _
    obtain ⟨C,hC⟩ := actual_primitive_chart_cover c hc (H x)
    exact mem_iUnion.mpr ⟨C,hC⟩
  obtain ⟨t,ht,hm,he,hs⟩ := exists_monotone_Icc_subset_open_cover_unitInterval_prod_self ho hcov
  refine ⟨t,ht,hm,he,?_⟩
  intro n m
  obtain ⟨C,hC⟩ := hs n m
  exact ⟨C,Set.image_subset_iff.mpr hC⟩
#print axioms primitive_values_local_difference
#print axioms primitive_edge_choice_independent
#print axioms primitive_path_partition
#print axioms primitive_square_partition
end ThomasYauPrimitive
end
