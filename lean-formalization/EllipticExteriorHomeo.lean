import EllipticExterior
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart
namespace ThomasYauInner

def outerInv (c s : ℝ) (p : Scaled c s) : ℂ :=
  p.val.2/(p.val.1*root (ratioX c s p.val.1))

theorem outerInv_param (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (w : outerW R) : outerInv c s (outerParam c s R hc.1 hR w).val=w.val := by
  unfold outerInv
  rw [outerParam_val]
  have hgood := outerW_good c s R ⟨hc.1.le,hc.2.le⟩ hR hss w.val w.property
  have hroot : root (annulusRatio c s w.val)≠0 := by
    intro hz
    have hh := root_sq (annulusRatio c s w.val)
    rw [hz,zero_pow (by norm_num : 2≠0)] at hh
    have h := hgood.2
    rw [← hh,Complex.zero_re] at h
    exact (lt_irrefl _ h)
  unfold scaledGraph annulusY
  dsimp only
  rw [ratioX_square]
  field_simp [hgood.1,hroot] <;> ring

theorem outerInv_cont (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    Continuous (fun p : outerCurve c s R => outerInv c s p.val) := by
  let x : outerCurve c s R→ℂ := fun p => p.val.val.1
  let y : outerCurve c s R→ℂ := fun p => p.val.val.2
  have hx : Continuous x := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hy : Continuous y := continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hx0 (p : outerCurve c s R) : x p≠0 := by
    intro hh
    have h := p.property
    change R^2≤‖x p‖ at h
    rw [hh,norm_zero] at h
    exact (not_le_of_gt (sq_pos_of_pos hR)) h
  have hratio : Continuous (fun p => ratioX c s (x p)) := by
    unfold ratioX
    exact (continuous_const.add (continuous_const.div hx hx0)).mul
      (continuous_const.add (continuous_const.div (hx.pow 2) (fun p => pow_ne_zero _ (hx0 p))))
  have hpos (p : outerCurve c s R) : 0<(ratioX c s (x p)).re := by
    obtain ⟨w,hw⟩ := (outerParam_bij c s R hc hR hss).2 p
    rw [← hw]
    change 0<(ratioX c s (outerParam c s R hc.1 hR w).val.val.1).re
    rw [outerParam_val]
    change 0<(ratioX c s (w.val^2)).re
    rw [ratioX_square]
    exact (outerW_good c s R ⟨hc.1.le,hc.2.le⟩ hR hss w.val w.property).2
  have hrc : Continuous (fun p => root (ratioX c s (x p))) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    unfold root
    exact hratio.continuousAt.cpow continuousAt_const (Or.inl (hpos p))
  have hroot (p : outerCurve c s R) : root (ratioX c s (x p))≠0 := by
    intro hh
    have he := root_sq (ratioX c s (x p))
    rw [hh,zero_pow (by norm_num : 2≠0)] at he
    have hp := hpos p
    rw [← he,Complex.zero_re] at hp
    exact lt_irrefl _ hp
  exact hy.div (hx.mul hrc) (fun p => mul_ne_zero (hx0 p) (hroot p))

def outerInvSubtype (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (p : outerCurve c s R) : outerW R := ⟨outerInv c s p.val,by
      obtain ⟨w,hw⟩ := (outerParam_bij c s R hc hR hss).2 p
      rw [← hw,outerInv_param c s R hc hR hss]
      exact w.property⟩

def exteriorHomeo (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    outerW R ≃ₜ outerCurve c s R := by
  let f := outerParam c s R hc.1 hR
  let g := outerInvSubtype c s R hc hR hss
  have hl : Function.LeftInverse g f := fun w => Subtype.ext (outerInv_param c s R hc hR hss w)
  have hr : Function.RightInverse g f := hl.rightInverse_of_surjective (outerParam_bij c s R hc hR hss).2
  exact ⟨⟨f,g,hl,hr⟩,outerParam_cont c s R hc hR hss,
    (outerInv_cont c s R hc hR hss).subtype_mk _⟩

#print axioms exteriorHomeo
end ThomasYauInner
