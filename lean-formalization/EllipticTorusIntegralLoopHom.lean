import EllipticTorusChordWindingFull
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def basedConjugatePath (c : ℝ) (hc : 0≤c)
    (p : Path (horizontal c hc 0) (horizontal c hc 0)) :
    Path (horizontal c hc 0) (horizontal c hc 0) :=
  (p.map (continuous_conjugate c)).cast (conjugate_start c hc).symm (conjugate_start c hc).symm

theorem based_conjugate_hom (c : ℝ) (hc : 0≤c) {p q : Path (horizontal c hc 0) (horizontal c hc 0)}
    (h : p.Homotopic q) : (basedConjugatePath c hc p).Homotopic (basedConjugatePath c hc q) := by
  obtain ⟨H⟩ := h
  exact ⟨endpointCastHom (H.map ⟨conjugate c,continuous_conjugate c⟩)
    (conjugate_start c hc).symm (conjugate_start c hc).symm⟩

theorem based_conjugate_symm (c : ℝ) (hc : 0≤c) (p : Path (horizontal c hc 0) (horizontal c hc 0)) :
    basedConjugatePath c hc p.symm=(basedConjugatePath c hc p).symm := by
  ext : 1
  funext t
  rfl

theorem integral_loop_signed_homotopy (c : ℝ) (hc : 0<c) :
    ((upperClosed c hc.le).Homotopic (upperChordLoop c hc.le) ∧
      (lowerClosed c hc.le).Homotopic (lowerChordLoop c hc.le)) ∨
    ((upperClosed c hc.le).symm.Homotopic (upperChordLoop c hc.le) ∧
      (lowerClosed c hc.le).symm.Homotopic (lowerChordLoop c hc.le)) := by
  have h := actual_closed_double_hom c hc
  rw [← old_upper_double c hc.le,double_flip_reverse c hc.le,←old_upper_double c hc.le] at h
  rcases h with h|h
  · left
    exact ⟨h,based_conjugate_hom c hc.le h⟩
  · right
    refine ⟨h,?_⟩
    have hl := based_conjugate_hom c hc.le h
    rw [based_conjugate_symm] at hl
    exact hl

def curveToTorus (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) : C(Curve c,PeriodicTorus) :=
  ⟨fun p => actualPeriodicTorusHomeo c s hc hs (scale c s p : OnePoint (Scaled c s)),
    (actualPeriodicTorusHomeo c s hc hs).continuous.comp (OnePoint.continuous_coe.comp (continuous_scale c s))⟩

theorem integral_torus_based_homotopy (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    let F := curveToTorus c s hc hs
    (((upperClosed c hc.1.le).map F.continuous).Homotopic ((upperChordLoop c hc.1.le).map F.continuous) ∧
      ((lowerClosed c hc.1.le).map F.continuous).Homotopic ((lowerChordLoop c hc.1.le).map F.continuous)) ∨
    ((((upperClosed c hc.1.le).symm).map F.continuous).Homotopic ((upperChordLoop c hc.1.le).map F.continuous) ∧
      (((lowerClosed c hc.1.le).symm).map F.continuous).Homotopic ((lowerChordLoop c hc.1.le).map F.continuous)) := by
  dsimp
  rcases integral_loop_signed_homotopy c hc.1 with h|h
  · exact Or.inl ⟨h.1.map _,h.2.map _⟩
  · exact Or.inr ⟨h.1.map _,h.2.map _⟩

#print axioms integral_loop_signed_homotopy
#print axioms integral_torus_based_homotopy
end ThomasYauInner
