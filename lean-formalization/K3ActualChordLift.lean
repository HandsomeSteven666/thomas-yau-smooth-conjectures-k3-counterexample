import K3InnerFluxExact
open scoped Topology
open Set Metric Topology
open ThomasYauCompact ThomasYauCuspFiber ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauInner
noncomputable section
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

theorem chord_proj_norm_le_one (c : ℝ) (hc : c∈Ioo (0:ℝ) 1) (upper : Bool) (t : unitInterval) :
    ‖if upper then chordUp c t else chordDown c t‖≤1 := by
  have hp : 0≤c*(1-t.val) := mul_nonneg hc.1.le (sub_nonneg.mpr t.property.2)
  have hq : c*(1-t.val)+t.val≤1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.2.le) (sub_nonneg.mpr t.property.2)]
  cases upper
  · change ‖((-c*(1-t.val):ℝ):ℂ)-(t.val:ℂ)*Complex.I‖≤1
    apply le_trans (norm_sub_le _ _) 
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg t.property.1,show -c*(1-t.val)= -(c*(1-t.val)) by ring,abs_neg,abs_of_nonneg hp]
    exact hq
  · change ‖((-c*(1-t.val):ℝ):ℂ)+(t.val:ℂ)*Complex.I‖≤1
    apply le_trans (norm_add_le _ _)
    rw [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg t.property.1,show -c*(1-t.val)= -(c*(1-t.val)) by ring,abs_neg,abs_of_nonneg hp]
    exact hq

theorem scaled_chord_inner_mem (c s r : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hss : s^2≤r^2) (upper : Bool)
    (t : unitInterval) : (actualChordScaledPoint c s hc.1.le upper t).val∈innerPiece c s r := by
  have h : ∃ u : unitInterval,
      (if upper then upperChordLoop c hc.1.le t else lowerChordLoop c hc.1.le t).val.1 =
        if upper then chordUp c u else chordDown c u := by
    cases upper
    · exact lower_chord_loop_proj c hc.1.le t
    · exact upper_chord_loop_proj c hc.1.le t
  obtain ⟨u,hu⟩ := h
  refine ⟨?_,(actualChordScaledPoint c s hc.1.le upper t).property⟩
  change ‖(s:ℂ)^2*(if upper then upperChordLoop c hc.1.le t else lowerChordLoop c hc.1.le t).val.1‖≤r^2
  rw [hu,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  calc
    _ ≤ s^2*1 := mul_le_mul_of_nonneg_left (chord_proj_norm_le_one c hc upper u) (sq_nonneg _)
    _ ≤ r^2 := by simpa

def actualK3ChordPoint (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (G : Curve c→ℝ)
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target) (hss : s^2≤r^2)
    (upper : Bool) (u : unitInterval) : globalReplacement e he c s r R a b hc.1 hs G :=
  let p := actualChordScaledPoint c s hc.1.le upper u
  have hm : p.val∈replacementSet c s r R a b hc.1 hs G :=
    Or.inl (scaled_chord_inner_mem c s r hc hss upper u)
  let z : e.target := ⟨p.val,ht hm⟩
  ⟨actualDarbouxEmbed e he z,Or.inl ((chartImage_membership e he _ z).mpr hm)⟩

theorem actualK3ChordPoint_cont (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (G : Curve c→ℝ)
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target) (hss : s^2≤r^2) (upper : Bool) :
    Continuous (actualK3ChordPoint e he c s r R a b hc hs G ht hss upper) := by
  have hp : Continuous (actualChordScaledPoint c s hc.1.le upper) := by
    cases upper
    · exact (continuous_scale c s).comp (lowerChordLoop c hc.1.le).continuous
    · exact (continuous_scale c s).comp (upperChordLoop c hc.1.le).continuous
  exact ((actualDarbouxEmbed_open e he).continuous.comp
    ((continuous_subtype_val.comp hp).subtype_mk _)).subtype_mk _

theorem actualK3ChordPoint_eq_iff (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (G : Curve c→ℝ)
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target) (hss : s^2≤r^2)
    (upper lower : Bool) (u v : unitInterval) :
    actualK3ChordPoint e he c s r R a b hc hs G ht hss upper u =
      actualK3ChordPoint e he c s r R a b hc hs G ht hss lower v ↔
      actualChordScaledPoint c s hc.1.le upper u=actualChordScaledPoint c s hc.1.le lower v := by
  let X : e.target := ⟨(actualChordScaledPoint c s hc.1.le upper u).val,
    ht (Or.inl (scaled_chord_inner_mem c s r hc hss upper u))⟩
  let Y : e.target := ⟨(actualChordScaledPoint c s hc.1.le lower v).val,
    ht (Or.inl (scaled_chord_inner_mem c s r hc hss lower v))⟩
  have hx : (actualK3ChordPoint e he c s r R a b hc hs G ht hss upper u).val=actualDarbouxEmbed e he X := rfl
  have hy : (actualK3ChordPoint e he c s r R a b hc hs G ht hss lower v).val=actualDarbouxEmbed e he Y := rfl
  constructor
  · intro h
    have h1 := congrArg (fun p : globalReplacement e he c s r R a b hc.1 hs G => p.val) h
    dsimp only at h1
    rw [hx,hy] at h1
    exact Subtype.ext (congrArg (fun z : e.target=>z.val) ((actualDarbouxEmbed_open e he).injective h1))
  · intro h
    apply Subtype.ext
    rw [hx,hy]
    exact congrArg (actualDarbouxEmbed e he) (Subtype.ext (congrArg (fun p : Scaled c s=>p.val) h))

theorem actualK3Chord_unique_cross (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (G : Curve c→ℝ)
    (ht : replacementSet c s r R a b hc.1 hs G⊆e.target) (hss : s^2≤r^2) :
    range (actualK3ChordPoint e he c s r R a b hc hs G ht hss true) ∩
      range (actualK3ChordPoint e he c s r R a b hc hs G ht hss false)=
      {actualK3ChordPoint e he c s r R a b hc hs G ht hss true 0} := by
  ext p
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    have hh := (actualK3ChordPoint_eq_iff e he c s r R a b hc hs G ht hss false true u t).mp hu
    have h := (scaleActualHomeo c s hs).injective hh.symm
    have h' := chord_loop_only_cross c hc.1.le t u h
    apply mem_singleton_iff.mpr
    apply (actualK3ChordPoint_eq_iff e he c s r R a b hc hs G ht hss true true t 0).mpr
    change scale c s (upperChordLoop c hc.1.le t)=scale c s (upperChordLoop c hc.1.le 0)
    rw [h',Path.source]
  · intro h
    rw [mem_singleton_iff.mp h]
    refine ⟨⟨0,rfl⟩,⟨0,?_⟩⟩
    apply (actualK3ChordPoint_eq_iff e he c s r R a b hc hs G ht hss false true 0 0).mpr
    change scale c s (lowerChordLoop c hc.1.le 0)=scale c s (upperChordLoop c hc.1.le 0)
    rw [Path.source,Path.source]

#print axioms scaled_chord_inner_mem
#print axioms actualK3ChordPoint_cont
#print axioms actualK3Chord_unique_cross
end ThomasYauCuspChart
