import EllipticOrientedChordIntersection
open scoped Topology
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def localChordInChart (c s : ℝ) (hc : 0≤c) (upper : Bool) (B : AffineComplexChart c s) (r : ℝ) : ℂ :=
  if hr : r∈Ioo (-1:ℝ) 1 then
    B.coord (actualChordScaledPoint c s hc upper (localOrientedTime r hr)).val
  else 0

theorem localChordCoordinate_at_zero (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool) :
    localChordCoordinate c s hc upper 0=0 := by
  rw [localChordCoordinate,dif_pos (by norm_num : (0:ℝ)∈Ioo (-1:ℝ) 1)]
  rw [(actual_oriented_chord_local c s hc hs upper 0 (by norm_num)).2]
  simp

theorem localChordInChart_eq_eventually (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool)
    (B : AffineComplexChart c s) :
    localChordInChart c s hc upper B =ᶠ[𝓝 (0:ℝ)]
      affineTransition c s (commonScaledChart c s) B ∘ localChordCoordinate c s hc upper := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with r hr
  obtain ⟨w,hw,hp⟩ := actual_oriented_chord_param c s hc hs upper r hr
  rw [localChordInChart,dif_pos hr]
  change _=affineTransition c s (commonScaledChart c s) B (localChordCoordinate c s hc upper r)
  rw [localChordCoordinate,dif_pos hr,(actual_oriented_chord_local c s hc hs upper r hr).2,←hw]
  rw [←hp,affineTransition,←(commonScaledChart c s).actual w]

theorem localChordInChart_hasDeriv (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool)
    (B : AffineComplexChart c s) (w : (commonScaledChart c s).domain) (v : B.domain)
    (hw : w.val=0) (h : (commonScaledChart c s).param w=B.param v) :
    HasDerivAt (localChordInChart c s hc upper B)
      (deriv (affineTransition c s (commonScaledChart c s) B) w.val * orientedDirectionFor c s hc upper) 0 := by
  have hF := (affineTransition_holomorphic c s (commonScaledChart c s) B w v h).hasDerivAt
  have hG := localChordCoordinate_deriv c s hc hs upper
  have he : w.val=localChordCoordinate c s hc upper 0 := hw.trans (localChordCoordinate_at_zero c s hc hs upper).symm
  exact (hF.comp_of_eq 0 hG he).congr_of_eventuallyEq (localChordInChart_eq_eventually c s hc hs upper B)

theorem actual_crossing_sign_in_all_affine_charts (c s : ℝ) (hc : 0≤c) (hs : s≠0)
    (B : AffineComplexChart c s) (w : (commonScaledChart c s).domain) (v : B.domain)
    (hw : w.val=0) (h : (commonScaledChart c s).param w=B.param v) :
    crossingSign (orientedChordDet (deriv (localChordInChart c s hc true B) 0)
      (deriv (localChordInChart c s hc false B) 0))= -1 := by
  rw [(localChordInChart_hasDeriv c s hc hs true B w v hw h).deriv,
    (localChordInChart_hasDeriv c s hc hs false B w v hw h).deriv]
  unfold crossingSign
  rw [if_pos (actual_local_cross_sign_invariant c s hc hs B w v h)]

theorem orientedChordDet_both_reverse (a b : ℂ) :
    orientedChordDet (-a) (-b)=orientedChordDet a b := by
  simp [orientedChordDet]

theorem actual_crossing_simultaneous_reverse (c s : ℝ) (hc : 0≤c) (hs : s≠0) (reverse : Bool) :
    crossingSign (orientedChordDet
      (if reverse then -deriv (localChordCoordinate c s hc true) 0 else deriv (localChordCoordinate c s hc true) 0)
      (if reverse then -deriv (localChordCoordinate c s hc false) 0 else deriv (localChordCoordinate c s hc false) 0)) = -1 := by
  cases reverse
  · exact (actualChordCrossingSign_neg_one c s hc hs).2
  · simp only [if_true,orientedChordDet_both_reverse]
    exact (actualChordCrossingSign_neg_one c s hc hs).2

#print axioms localChordInChart_hasDeriv
#print axioms actual_crossing_sign_in_all_affine_charts
#print axioms actual_crossing_simultaneous_reverse
end ThomasYauInner
