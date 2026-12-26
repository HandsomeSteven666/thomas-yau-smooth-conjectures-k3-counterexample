import EllipticFiniteAtlas
open scoped Topology
noncomputable section
open Set Metric Topology Filter
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem affineTransition_value (c s : ℝ) (A B : AffineComplexChart c s)
    (w : A.domain) (v : B.domain) (h : A.param w=B.param v) :
    affineTransition c s A B w.val=v.val := by
  unfold affineTransition
  rw [← A.actual w,h,B.inverse]

theorem affineTransition_comp_eventually (c s : ℝ) (A B : AffineComplexChart c s)
    (w : A.domain) (v : B.domain) (h : A.param w=B.param v) :
    (affineTransition c s B A ∘ affineTransition c s A B) =ᶠ[𝓝 w.val] id := by
  let O : Set A.domain := A.param ⁻¹' Set.range B.param
  have ho : IsOpen O := B.open_param.isOpen_range.preimage A.open_param.continuous
  have hwo : w∈O := ⟨v,h.symm⟩
  let W : Set ℂ := Subtype.val '' O
  have hW : IsOpen W := A.open_domain.isOpenEmbedding_subtypeVal.isOpenMap _ ho
  have hwW : w.val∈W := ⟨w,hwo,rfl⟩
  filter_upwards [hW.mem_nhds hwW] with z hz
  obtain ⟨u,hu,rfl⟩ := hz
  obtain ⟨v',hv'⟩ := hu
  change affineTransition c s B A (affineTransition c s A B u.val)=u.val
  rw [affineTransition_value c s A B u v' hv'.symm,
      affineTransition_value c s B A v' u hv']

theorem affineTransition_derivative_nonzero (c s : ℝ) (A B : AffineComplexChart c s)
    (w : A.domain) (v : B.domain) (h : A.param w=B.param v) :
    deriv (affineTransition c s A B) w.val≠0 := by
  let d := deriv (affineTransition c s A B) w.val
  let e := deriv (affineTransition c s B A) v.val
  have h1 := (affineTransition_holomorphic c s A B w v h).hasDerivAt
  have h2 := (affineTransition_holomorphic c s B A v w h.symm).hasDerivAt
  have hv := affineTransition_value c s A B w v h
  have h2' : HasDerivAt (affineTransition c s B A) e (affineTransition c s A B w.val) := by rw [hv]; exact h2
  have hd := (h2'.comp w.val h1).congr_of_eventuallyEq (affineTransition_comp_eventually c s A B w v h).symm
  have he : e*d=1 := hd.unique (hasDerivAt_id w.val)
  intro hz
  change d=0 at hz
  rw [hz,mul_zero] at he
  exact zero_ne_one he

-- Complex multiplication, the derivative of a one-variable holomorphic transition,
-- preserves the real orientation precisely when the complex derivative is nonzero.
def complexJacobianDet (d : ℂ) : ℝ := d.re*d.re-(-d.im)*d.im

theorem complexJacobianDet_pos (d : ℂ) (hd : d≠0) : 0<complexJacobianDet d := by
  unfold complexJacobianDet
  have hn := Complex.normSq_pos.mpr hd
  rw [Complex.normSq_apply] at hn
  nlinarith

theorem affineTransition_orientation (c s : ℝ) (A B : AffineComplexChart c s)
    (w : A.domain) (v : B.domain) (h : A.param w=B.param v) :
    0<complexJacobianDet (deriv (affineTransition c s A B) w.val) :=
  complexJacobianDet_pos _ (affineTransition_derivative_nonzero c s A B w v h)

#print axioms affineTransition_derivative_nonzero
#print axioms affineTransition_orientation
end ThomasYauInner
