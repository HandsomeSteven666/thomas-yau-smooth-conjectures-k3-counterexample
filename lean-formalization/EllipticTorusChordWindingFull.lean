import EllipticTorusChordWinding
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem actual_chordHalf_grid (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool)
    (b : Bool) (hw : ∀ t : unitInterval, scale c s (chordHalf c hc.1.le upper t)=
      triangleSheet c s b (chordTriangleInput c s hc hs upper t)) (t : unitInterval) :
    actualPeriodicTorusHomeo c s hc hs (scale c s (chordHalf c hc.1.le upper t) : OnePoint (Scaled c s)) =
      torusChordModel upper (if b then (t.val:PeriodCircle) else ((-t.val:ℝ):PeriodCircle)) := by
  rw [hw]
  change actualPeriodicTorusHomeo c s hc hs (canonicalFacePoint c s hc hs none b (simplexEdgeInput (if upper then 2 else 1) t))=_
  rw [actualTorus_face,periodic_grid_chord_point]

theorem flipped_chordHalf_grid (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool)
    (b : Bool) (hw : ∀ t : unitInterval, scale c s (chordHalf c hc.1.le upper t)=
      triangleSheet c s b (chordTriangleInput c s hc hs upper t)) (t : unitInterval) :
    actualPeriodicTorusHomeo c s hc hs (scale c s (flip c (chordHalf c hc.1.le upper t)) : OnePoint (Scaled c s)) =
      torusChordModel upper (if !b then (t.val:PeriodCircle) else ((-t.val:ℝ):PeriodCircle)) := by
  have h : scale c s (flip c (chordHalf c hc.1.le upper t)) =
      triangleSheet c s (!b) (chordTriangleInput c s hc hs upper t) := by
    apply Subtype.ext
    have he := congrArg (fun p : Scaled c s => (p.val.1,-p.val.2)) (hw t)
    cases b <;> simpa [scale,ThomasYauClosedPaths.flip,triangleSheet,mul_neg] using he
  rw [h]
  change actualPeriodicTorusHomeo c s hc hs (canonicalFacePoint c s hc hs none (!b) (simplexEdgeInput (if upper then 2 else 1) t))=_
  rw [actualTorus_face,periodic_grid_chord_point]

theorem conjugate_flip_commute (c : ℝ) (p : Curve c) :
    conjugate c (flip c p)=flip c (conjugate c p) := by
  apply Subtype.ext
  simp [conjugate,ThomasYauClosedPaths.flip]

def chordTwoParam (t : unitInterval) (h : (t:ℝ)≤1/2) : unitInterval :=
  ⟨2*t.val,by linarith [t.property.1],by linarith⟩
def chordBackParam (t : unitInterval) (h : ¬(t:ℝ)≤1/2) : unitInterval :=
  ⟨2-2*t.val,by linarith [t.property.2],by linarith⟩

theorem compactChord_forward (c s : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) (h : (t:ℝ)≤1/2) :
    (if upper then compactUpperChord c s hc else compactLowerChord c s hc) t =
    (scale c s (chordHalf c hc upper (chordTwoParam t h)) : OnePoint (Scaled c s)) := by
  cases upper
  · change (scale c s (conjugate c (upperChordLoop c hc t)) : OnePoint (Scaled c s))=_
    rw [upperChordLoop,doublePath,Path.trans_apply,dif_pos h]
    rfl
  · change (scale c s (upperChordLoop c hc t) : OnePoint (Scaled c s))=_
    rw [upperChordLoop,doublePath,Path.trans_apply,dif_pos h]
    rfl

theorem compactChord_backward (c s : ℝ) (hc : 0≤c) (upper : Bool) (t : unitInterval) (h : ¬(t:ℝ)≤1/2) :
    (if upper then compactUpperChord c s hc else compactLowerChord c s hc) t =
    (scale c s (flip c (chordHalf c hc upper (chordBackParam t h))) : OnePoint (Scaled c s)) := by
  cases upper
  · change (scale c s (conjugate c (upperChordLoop c hc t)) : OnePoint (Scaled c s))=_
    rw [upperChordLoop,doublePath,Path.trans_apply,dif_neg h,Path.symm_apply]
    change (scale c s (conjugate c (flip c (liftPath c hc 1 _))) : OnePoint (Scaled c s))=_
    rw [conjugate_flip_commute]
    have he : unitInterval.symm (⟨2*t.val-1,by linarith,by linarith [t.property.2]⟩ : unitInterval)=chordBackParam t h := by
      apply Subtype.ext
      change 1-(2*t.val-1)=2-2*t.val
      ring
    change (scale c s (ThomasYauClosedPaths.flip c (chordHalf c hc false (unitInterval.symm ⟨2*t.val-1,by linarith,by linarith [t.property.2]⟩))) : OnePoint (Scaled c s))=_
    rw [he]
  · change (scale c s (upperChordLoop c hc t) : OnePoint (Scaled c s))=_
    rw [upperChordLoop,doublePath,Path.trans_apply,dif_neg h,Path.symm_apply]
    have he : unitInterval.symm (⟨2*t.val-1,by linarith,by linarith [t.property.2]⟩ : unitInterval)=chordBackParam t h := by
      apply Subtype.ext
      change 1-(2*t.val-1)=2-2*t.val
      ring
    change (scale c s (ThomasYauClosedPaths.flip c (chordHalf c hc true (unitInterval.symm ⟨2*t.val-1,by linarith,by linarith [t.property.2]⟩))) : OnePoint (Scaled c s))=_
    rw [he]

theorem actual_chord_signed_winding (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (upper : Bool) :
    ∃ b : Bool, ∀ t : unitInterval,
      actualPeriodicTorusHomeo c s hc hs ((if upper then compactUpperChord c s hc.1.le else compactLowerChord c s hc.1.le) t)=
      torusChordModel upper (if b then ((2*t.val:ℝ):PeriodCircle) else ((-2*t.val:ℝ):PeriodCircle)) := by
  obtain ⟨b,hw⟩ := actual_chordHalf_sheet c s hc hs upper
  refine ⟨b,fun t=>?_⟩
  by_cases h : (t:ℝ)≤1/2
  · rw [compactChord_forward c s hc.1.le upper t h,actual_chordHalf_grid c s hc hs upper b hw]
    cases b
    · congr 1
      change ((-(2*t.val):ℝ):PeriodCircle)=((-2*t.val:ℝ):PeriodCircle)
      congr 1; ring
    · rfl
  · rw [compactChord_backward c s hc.1.le upper t h,flipped_chordHalf_grid c s hc hs upper b hw]
    congr 1
    cases b
    · change ((2-2*t.val:ℝ):PeriodCircle)=((-2*t.val:ℝ):PeriodCircle)
      apply periodic_coord_shift; right; left; ring
    · change ((-(2-2*t.val):ℝ):PeriodCircle)=((2*t.val:ℝ):PeriodCircle)
      apply periodic_coord_shift; right; right; ring

-- The signs of the oriented two generators do not affect unimodularity.
def signedIntegerChordMap (a b : Bool) (q : ℤ×ℤ) : ℤ×ℤ :=
  (if a then q.1 else -q.1,(if a then q.1 else -q.1)+(if b then q.2 else -q.2))

theorem signedIntegerChordMap_bijective (a b : Bool) : Function.Bijective (signedIntegerChordMap a b) := by
  constructor
  · intro p q h
    apply Prod.ext
    · have h1 := congrArg Prod.fst h
      cases a <;> simp [signedIntegerChordMap] at h1 <;> omega
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      cases a <;> cases b <;> simp [signedIntegerChordMap] at h1 h2 <;> omega
  · intro p
    refine ⟨(if a then p.1 else -p.1,if b then p.2-p.1 else -(p.2-p.1)),?_⟩
    cases a <;> cases b <;> apply Prod.ext <;> simp [signedIntegerChordMap]

#print axioms actual_chord_signed_winding
#print axioms signedIntegerChordMap_bijective
end ThomasYauInner
