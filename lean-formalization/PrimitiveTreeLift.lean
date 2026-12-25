import PrimitiveRayIntegral
open scoped Topology
noncomputable section
open Set Filter MeasureTheory Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive

def graphCurve (c : ℝ) (hc : 0<c) : C(SixEdgeGraph,Curve c) :=
  (globalTreeIncl c).comp ⟨actualGraphHomeo c hc,(actualGraphHomeo c hc).continuous⟩
theorem graphCurve_compute (c : ℝ) (hc : 0<c) (p : SixIntervals) :
    graphCurve c hc (Quotient.mk graphSetoid p)=rayPath c hc p.1.1 p.1.2 p.2 := rfl

theorem ray_difference_locally_constant {c : ℝ} (hc : 0<c) (C : PrimitiveChart c) (i : Fin 3) (s : Bool) :
    IsLocallyConstant (fun t : (rayPath c hc i s) ⁻¹' C.source =>
      signedRayPrimitive c i s t.val-chartValue C (rayPath c hc i s t.val)) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro t
  have hU : IsOpen ((rayPath c hc i s) ⁻¹' C.source) := C.source_open.preimage (rayPath c hc i s).continuous
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hU t.val t.property
  refine ⟨Subtype.val ⁻¹' Metric.ball t.val r,Metric.isOpen_ball.preimage continuous_subtype_val,Metric.mem_ball_self hr,?_⟩
  intro v hv
  have hv' : dist v.val t.val<r := hv
  have hseg : ∀ a b : unitInterval, a≤b → a∈({t.val,v.val}:Set unitInterval) → b∈({t.val,v.val}:Set unitInterval) →
      rayPath c hc i s '' Icc a b⊆C.source := by
    intro a b hab ha hb
    rintro q ⟨w,hw,rfl⟩
    apply hsub
    change dist w t.val<r
    have hw1 : (a:ℝ)≤(w:ℝ) := hw.1
    have hw2 : (w:ℝ)≤(b:ℝ) := hw.2
    simp only [mem_insert_iff,mem_singleton_iff] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    all_goals
      change |(w:ℝ)-(t.val:ℝ)|<r
      change |(v.val:ℝ)-(t.val:ℝ)|<r at hv'
      rw [abs_lt] at hv' ⊢
      constructor <;> linarith
  rcases le_total t.val v.val with h|h
  · have he := rayChart_increment hc C i s t.val v.val h (hseg _ _ h (by simp) (by simp))
    change signedRayPrimitive c i s v.val-chartValue C (rayPath c hc i s v.val)=
      signedRayPrimitive c i s t.val-chartValue C (rayPath c hc i s t.val)
    linarith
  · have he := rayChart_increment hc C i s v.val t.val h (hseg _ _ h (by simp) (by simp))
    change signedRayPrimitive c i s v.val-chartValue C (rayPath c hc i s v.val)=
      signedRayPrimitive c i s t.val-chartValue C (rayPath c hc i s t.val)
    linarith

def graphOverlap (c : ℝ) (hc : 0<c) (C : PrimitiveChart c) : Set SixEdgeGraph :=
  graphCurve c hc ⁻¹' C.source
theorem graphOverlap_open (c : ℝ) (hc : 0<c) (C : PrimitiveChart c) : IsOpen (graphOverlap c hc C) :=
  C.source_open.preimage (graphCurve c hc).continuous
theorem graph_primitive_difference_locally_constant (c : ℝ) (hc : 0<c) (C : PrimitiveChart c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0) :
    IsLocallyConstant (fun p : graphOverlap c hc C =>
      graphPrimitive c hu hl p.val-chartValue C (graphCurve c hc p.val)) := by
  let V := graphOverlap c hc C
  let q : SixIntervals→SixEdgeGraph := Quotient.mk graphSetoid
  have hq : IsQuotientMap q := isQuotientMap_quotient_mk'
  have hqr := hq.restrictPreimage_isOpen (graphOverlap_open c hc C)
  let f : V→ℝ := fun p => graphPrimitive c hu hl p.val-chartValue C (graphCurve c hc p.val)
  have hloc : IsLocallyConstant (f ∘ V.restrictPreimage q) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    let i := x.val.1.1
    let s := x.val.1.2
    let t : (rayPath c hc i s) ⁻¹' C.source := ⟨x.val.2, x.property⟩
    have ht := (IsLocallyConstant.iff_eventually_eq _).mp (ray_difference_locally_constant hc C i s) t
    obtain ⟨U,hU,hxU,hUeq⟩ := (IsLocallyConstant.iff_exists_open _).mp (ray_difference_locally_constant hc C i s) t
    -- pull the relative open neighborhood on the fixed discrete edge back to the full preimage
    obtain ⟨W,hW,rfl⟩ := isOpen_induced_iff.mp hU
    have hlabel : ∀ᶠ y in 𝓝 x, y.val.1=x.val.1 := by
      exact (isOpen_discrete ({x.val.1}:Set (Fin 3×Bool))).mem_nhds (by simp) |>
        (continuous_fst.comp continuous_subtype_val).continuousAt.tendsto
    have hw : ∀ᶠ y in 𝓝 x, y.val.2∈W :=
      (continuous_snd.comp continuous_subtype_val).continuousAt.tendsto (hW.mem_nhds hxU)
    filter_upwards [hlabel,hw] with y hy hyW
    let v : (rayPath c hc i s) ⁻¹' C.source := ⟨y.val.2,by
      have h := y.property
      change graphCurve c hc (q y.val)∈C.source at h
      rw [graphCurve_compute] at h
      simpa only [i,s,hy] using h⟩
    have he := hUeq v hyW
    change signedRayPrimitive c i s y.val.2-chartValue C (rayPath c hc i s y.val.2)=
      signedRayPrimitive c i s x.val.2-chartValue C (rayPath c hc i s x.val.2) at he
    change graphPrimitive c hu hl (q y.val)-chartValue C (graphCurve c hc (q y.val))=
      graphPrimitive c hu hl (q x.val)-chartValue C (graphCurve c hc (q x.val))
    rw [graphCurve_compute,graphCurve_compute]
    change signedRayPrimitive c y.val.1.1 y.val.1.2 y.val.2-chartValue C (rayPath c hc y.val.1.1 y.val.1.2 y.val.2)=
      signedRayPrimitive c x.val.1.1 x.val.1.2 x.val.2-chartValue C (rayPath c hc x.val.1.1 x.val.1.2 x.val.2)
    rw [hy]
    exact he
  intro S
  apply hqr.isOpen_preimage.mp
  exact hloc S
#print axioms ray_difference_locally_constant
#print axioms graph_primitive_difference_locally_constant
end ThomasYauPrimitive
end
