import EllipticPeriodicTorusHomeo
import ScaledPeriodExactness
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem actualTorus_face (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : Option (Fin 3)) (b : Bool) (x : triangleSimplex) :
    actualPeriodicTorusHomeo c s hc hs (canonicalFacePoint c s hc hs a b x)=periodicGridPoint (a,b) x := by
  let q : ReferenceSurface := Quotient.mk _ ⟨(a,b),x⟩
  have h : referenceSurfaceHomeo c s hc hs q=canonicalFacePoint c s hc hs a b x := rfl
  rw [←h]
  change referencePeriodicTorusHomeo ((referenceSurfaceHomeo c s hc hs).symm (referenceSurfaceHomeo c s hc hs q))=_
  rw [Homeomorph.symm_apply_apply]
  rfl

def compactUpperChord (c s : ℝ) (hc : 0≤c) (t : unitInterval) : OnePoint (Scaled c s) :=
  (scale c s (upperChordLoop c hc t) : OnePoint (Scaled c s))
def compactLowerChord (c s : ℝ) (hc : 0≤c) (t : unitInterval) : OnePoint (Scaled c s) :=
  (scale c s (lowerChordLoop c hc t) : OnePoint (Scaled c s))

theorem upperTriangle_projection (c s : ℝ) (t : unitInterval) :
    triangleParam c s (simplexEdgeInput 2 t).val=(s:ℂ)^2*chordUp c t := by
  apply Complex.ext <;>
    norm_num [triangleParam,simplexEdgeInput,innerEdgeParam,chordUp,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide,pow_two,Complex.mul_re,Complex.mul_im]; all_goals ring

theorem lowerTriangle_projection (c s : ℝ) (t : unitInterval) :
    triangleParam c s (simplexEdgeInput 1 t).val=(s:ℂ)^2*chordDown c t := by
  apply Complex.ext <;>
    norm_num [triangleParam,simplexEdgeInput,innerEdgeParam,chordDown,pow_two,Complex.mul_re,Complex.mul_im]; all_goals ring

theorem compact_chord_face_range (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (up : Bool) :
    range (if up then compactUpperChord c s hc.1.le else compactLowerChord c s hc.1.le) =
    {p | ∃ (b : Bool) (t : unitInterval), canonicalFacePoint c s hc hs none b
      (simplexEdgeInput (if up then 2 else 1) t)=p} := by
  have hproj (t : unitInterval) : triangleParam c s (simplexEdgeInput (if up then 2 else 1) t).val =
      (s:ℂ)^2*(if up then chordUp c t else chordDown c t) := by
    cases up
    · exact lowerTriangle_projection c s t
    · exact upperTriangle_projection c s t
  have hloop (p : Curve c) :
      p∈range (if up then upperChordLoop c hc.1.le else lowerChordLoop c hc.1.le) ↔
      ∃ t : unitInterval, p.val.1=(if up then chordUp c t else chordDown c t) := by
    cases up
    · exact lowerChordLoop_range_iff c hc.1.le p
    · exact upperChordLoop_range_iff c hc.1.le p
  ext p
  constructor
  · rintro ⟨u,rfl⟩
    let z := (if up then (upperChordLoop c hc.1.le : unitInterval → Curve c) else (lowerChordLoop c hc.1.le : unitInterval → Curve c)) u
    have hz : z∈range (if up then upperChordLoop c hc.1.le else lowerChordLoop c hc.1.le) := ⟨u,rfl⟩
    obtain ⟨t,ht⟩ := (hloop z).mp hz
    let v := (triangleHomeo c s hc.1 hs) (simplexEdgeInput (if up then 2 else 1) t)
    have hv : (scale c s z).val.1=v.val := by
      change (s:ℂ)^2*z.val.1=triangleParam c s (simplexEdgeInput (if up then 2 else 1) t).val
      rw [ht, hproj]
    have hm : scale c s z∈range (triangleSheet c s true)∪range (triangleSheet c s false) :=
      (triangleSheets_cover c s).symm ▸ (show (scale c s z).val.1∈branchTriangle c s by rw [hv]; exact v.property)
    rcases hm with ⟨w,hw⟩|⟨w,hw⟩
    · have he : w=v := by
        apply Subtype.ext
        exact (congrArg (fun p : Scaled c s => p.val.1) hw).trans hv
      subst w
      refine ⟨true,t,?_⟩
      cases up <;> exact congrArg (fun p : Scaled c s => (p : OnePoint (Scaled c s))) hw
    · have he : w=v := by
        apply Subtype.ext
        exact (congrArg (fun p : Scaled c s => p.val.1) hw).trans hv
      subst w
      refine ⟨false,t,?_⟩
      cases up <;> exact congrArg (fun p : Scaled c s => (p : OnePoint (Scaled c s))) hw
  · rintro ⟨b,t,rfl⟩
    let v := triangleSheet c s b ((triangleHomeo c s hc.1 hs) (simplexEdgeInput (if up then 2 else 1) t))
    let z := unscaleActual c s hs v
    have hv : scale c s z=v := (scaleActualHomeo c s hs).right_inv v
    have hp : (s:ℂ)^2*z.val.1=(s:ℂ)^2*(if up then chordUp c t else chordDown c t) := by
      rw [←hproj]
      exact congrArg (fun p : Scaled c s => p.val.1) hv
    have hn : (s:ℂ)≠0 := by exact_mod_cast hs
    have hz := mul_left_cancel₀ (pow_ne_zero 2 hn) hp
    obtain ⟨u,hu⟩ := (hloop z).mpr ⟨t,hz⟩
    refine ⟨u,?_⟩
    cases up <;> change (scale c s _ : OnePoint (Scaled c s))=(v : OnePoint (Scaled c s)) <;>
      exact congrArg (fun p : Scaled c s => (p : OnePoint (Scaled c s))) ((congrArg (scale c s) hu).trans hv)

#print axioms actualTorus_face
#print axioms compact_chord_face_range
end ThomasYauInner
