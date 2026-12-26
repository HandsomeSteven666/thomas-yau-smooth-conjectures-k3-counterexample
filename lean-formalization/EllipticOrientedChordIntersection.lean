import EllipticOrientedChordArc
open scoped Topology
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem actual_oriented_chord_param (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool)
    (r : ℝ) (hr : r∈Ioo (-1:ℝ) 1) :
    ∃ w : (commonScaledChart c s).domain, w.val=(r:ℂ)*orientedDirectionFor c s hc upper ∧
      (commonScaledChart c s).param w=actualChordScaledPoint c s hc upper (localOrientedTime r hr) := by
  let p := actualChordScaledPoint c s hc upper (localOrientedTime r hr)
  have he := actual_oriented_chord_local c s hc hs upper r hr
  let H := scaledBranchCoordinate c s (commonScaledBranch c s) (commonScaledU s) (commonScaledG s)
    (commonScaledG_hol s).continuousOn (commonScaledG_properties c s)
  let w := H ⟨p,he.1⟩
  refine ⟨w,he.2,?_⟩
  exact congrArg Subtype.val (H.left_inv ⟨p,he.1⟩)

theorem scaled_chord_unique_cross (c s : ℝ) (hc : 0≤c) (hs : s≠0) :
    range (compactUpperChord c s hc)∩range (compactLowerChord c s hc)=
      {(scale c s (horizontal c hc 0):OnePoint (Scaled c s))} := by
  ext p
  constructor
  · rintro ⟨⟨t,rfl⟩,⟨u,hu⟩⟩
    have h := (scaleActualHomeo c s hs).injective (OnePoint.coe_injective hu.symm)
    change upperChordLoop c hc t=lowerChordLoop c hc u at h
    have h' := chord_loop_only_cross c hc t u h
    change (scale c s (upperChordLoop c hc t):OnePoint (Scaled c s))=_
    rw [h']
  · intro hp
    rw [mem_singleton_iff.mp hp]
    refine ⟨⟨0,?_⟩,⟨0,?_⟩⟩
    · change (scale c s (upperChordLoop c hc 0):OnePoint (Scaled c s))=_
      rw [Path.source]
    · change (scale c s (lowerChordLoop c hc 0):OnePoint (Scaled c s))=_
      rw [Path.source]

def localChordCoordinate (c s : ℝ) (hc : 0≤c) (upper : Bool) (r : ℝ) : ℂ :=
  if hr : r∈Ioo (-1:ℝ) 1 then
    (commonScaledChart c s).coord (actualChordScaledPoint c s hc upper (localOrientedTime r hr)).val
  else 0

theorem localChordCoordinate_eventually (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool) :
    localChordCoordinate c s hc upper =ᶠ[𝓝 (0:ℝ)] fun r => (r:ℂ)*orientedDirectionFor c s hc upper := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ)<0 by norm_num) (show (0:ℝ)<1 by norm_num)] with r hr
  rw [localChordCoordinate,dif_pos hr]
  exact (actual_oriented_chord_local c s hc hs upper r hr).2

theorem localChordCoordinate_deriv (c s : ℝ) (hc : 0≤c) (hs : s≠0) (upper : Bool) :
    HasDerivAt (localChordCoordinate c s hc upper) (orientedDirectionFor c s hc upper) (0:ℝ) := by
  have h : HasDerivAt (fun r : ℝ => (r:ℂ)*orientedDirectionFor c s hc upper)
      (orientedDirectionFor c s hc upper) (0:ℝ) := by
    simpa using (((hasDerivAt_id (0:ℂ)).mul_const (orientedDirectionFor c s hc upper)).comp_ofReal)
  exact h.congr_of_eventuallyEq (localChordCoordinate_eventually c s hc hs upper)

theorem actual_local_tangent_det (c s : ℝ) (hc : 0≤c) (hs : s≠0) :
    orientedChordDet (deriv (localChordCoordinate c s hc true) 0)
      (deriv (localChordCoordinate c s hc false) 0) = -s^2 := by
  rw [(localChordCoordinate_deriv c s hc hs true).deriv,(localChordCoordinate_deriv c s hc hs false).deriv]
  exact orientedChordDirection_negative c s hc hs

theorem orientedChordDet_mul (d a b : ℂ) :
    orientedChordDet (d*a) (d*b)=complexJacobianDet d*orientedChordDet a b := by
  unfold orientedChordDet complexJacobianDet
  simp only [Complex.mul_re,Complex.mul_im]
  ring

-- Every actual oriented affine chart transition preserves the sign of the
-- crossing determinant, using the already proved positive real Jacobian.
theorem actual_local_cross_sign_invariant (c s : ℝ) (hc : 0≤c) (hs : s≠0)
    (B : AffineComplexChart c s) (w : (commonScaledChart c s).domain) (v : B.domain)
    (h : (commonScaledChart c s).param w=B.param v) :
    orientedChordDet
      (deriv (affineTransition c s (commonScaledChart c s) B) w.val * orientedDirectionFor c s hc true)
      (deriv (affineTransition c s (commonScaledChart c s) B) w.val * orientedDirectionFor c s hc false)<0 := by
  rw [orientedChordDet_mul]
  exact mul_neg_of_pos_of_neg (affineTransition_orientation c s (commonScaledChart c s) B w v h) (by
    change orientedChordDet (orientedChordDirection c s hc) (starRingEnd ℂ (orientedChordDirection c s hc))<0
    rw [orientedChordDirection_negative c s hc hs]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hs))

def crossingSign (d : ℝ) : ℤ := if d<0 then -1 else if 0<d then 1 else 0

-- Because the actual two ranges meet at exactly one point, their signed
-- crossing count is this local sign. This does not define a general homology pairing.
def actualChordCrossingSign (c s : ℝ) (hc : 0≤c) : ℤ :=
  crossingSign (orientedChordDet (deriv (localChordCoordinate c s hc true) 0)
    (deriv (localChordCoordinate c s hc false) 0))

theorem actualChordCrossingSign_neg_one (c s : ℝ) (hc : 0≤c) (hs : s≠0) :
    range (compactUpperChord c s hc)∩range (compactLowerChord c s hc)=
      {(scale c s (horizontal c hc 0):OnePoint (Scaled c s))} ∧ actualChordCrossingSign c s hc = -1 := by
  refine ⟨scaled_chord_unique_cross c s hc hs,?_⟩
  unfold actualChordCrossingSign crossingSign
  rw [actual_local_tangent_det c s hc hs,if_pos (neg_neg_of_pos (sq_pos_of_ne_zero hs))]

#print axioms actual_oriented_chord_param
#print axioms scaled_chord_unique_cross
#print axioms actual_local_tangent_det
#print axioms actual_local_cross_sign_invariant
#print axioms actualChordCrossingSign_neg_one
end ThomasYauInner
