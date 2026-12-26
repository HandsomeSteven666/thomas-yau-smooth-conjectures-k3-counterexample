import InnerScaledTopology
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def innerBoundary (c s r : ℝ) : Set (ℂ × ℂ) :=
  {p | ‖p.1‖=r^2 ∧ p.2^2=(p.1+(c:ℂ)*(s:ℂ)^2)*(p.1^2+(s:ℂ)^4)}

theorem boundary_good (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hr : 0<r) (hs : s^2≤r^2/4) (w : sphere (0:ℂ) r) : w.val∈annulusGood c s := by
  have hnorm : ‖w.val‖=r := by simpa [mem_sphere,dist_zero_right] using w.property
  obtain ⟨hn,hsmall⟩ := ratio_small_of_radius s r hr hs w.val hnorm.ge
  exact annulusGood_small c s hc _ hn hsmall

def innerBoundaryParam (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1) (hr : 0<r)
    (hs : s^2≤r^2/4) (w : sphere (0:ℂ) r) : innerBoundary c s r := by
  have hw := boundary_good c s r hc hr hs w
  have hnorm : ‖w.val‖=r := by simpa [mem_sphere,dist_zero_right] using w.property
  refine ⟨(w.val^2,annulusY c s w.val),?_ ,?_⟩
  · change ‖w.val^2‖=r^2
    rw [norm_pow,hnorm]
  · change annulusY c s w.val ^2=(w.val^2+(c:ℂ)*(s:ℂ)^2)*((w.val^2)^2+(s:ℂ)^4)
    rw [annulusY_actual_sq c s w.val hw.1]
    ring

theorem innerBoundaryParam_inj (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1) (hr : 0<r)
    (hs : s^2≤r^2/4) : Function.Injective (innerBoundaryParam c s r hc hr hs) := by
  intro u v h
  have hu := boundary_good c s r hc hr hs u
  have hx : u.val^2=v.val^2 := congrArg (fun p : innerBoundary c s r => p.val.1) h
  have hy : annulusY c s u.val=annulusY c s v.val := congrArg (fun p : innerBoundary c s r => p.val.2) h
  have he : (u.val-v.val)*(u.val+v.val)=0 := by linear_combination hx
  apply Subtype.ext
  rcases mul_eq_zero.mp he with hd|hd
  · exact sub_eq_zero.mp hd
  have hv : v.val= -u.val := by linear_combination hd
  rw [hv,annulusY_neg] at hy
  have h0 : annulusY c s u.val=0 := by linear_combination hy/2
  exact False.elim ((annulusY_ne_zero c s u.val hu) h0)

theorem innerBoundaryParam_surj (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1) (hr : 0<r)
    (hs : s^2≤r^2/4) : Function.Surjective (innerBoundaryParam c s r hc hr hs) := by
  intro p
  let w := root p.val.1
  have hx : w^2=p.val.1 := root_sq _
  have he := congrArg norm hx
  rw [norm_pow,p.property.1] at he
  have hnorm : ‖w‖=r := le_antisymm
    (le_of_sq_le_sq he.le hr.le) (le_of_sq_le_sq he.ge (norm_nonneg w))
  let ww : sphere (0:ℂ) r := ⟨w,by simpa [mem_sphere,dist_zero_right] using hnorm⟩
  have hw := boundary_good c s r hc hr hs ww
  have hscaled : p.val.2^2=(w^2+(c:ℂ)*(s:ℂ)^2)*(w^4+(s:ℂ)^4) := by
    rw [show w^4=(w^2)^2 by ring,hx]; exact p.property.2
  rcases scaled_fibre_two_sheets c s w p.val.2 hw hscaled with h|h
  · exact ⟨ww,Subtype.ext (Prod.ext hx h.symm)⟩
  · let wn : sphere (0:ℂ) r := ⟨-w,by simpa [mem_sphere,dist_zero_right,norm_neg] using hnorm⟩
    have hx' : (-w)^2=p.val.1 := by rw [neg_pow,show (-1:ℂ)^2=1 by norm_num,one_mul,hx]
    exact ⟨wn,Subtype.ext (Prod.ext hx' h.symm)⟩

theorem innerBoundaryParam_cont (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1) (hr : 0<r)
    (hs : s^2≤r^2/4) : Continuous (innerBoundaryParam c s r hc hr hs) := by
  apply Continuous.subtype_mk
  apply continuous_iff_continuousAt.mpr
  intro w
  exact ((continuous_subtype_val.continuousAt).pow 2).prodMk
    ((annulusY_diff c s w.val (boundary_good c s r hc hr hs w)).continuousAt.comp continuous_subtype_val.continuousAt)

def actualInnerBoundaryHomeo (c s r : ℝ) (hc : c∈Icc (0:ℝ) 1) (hr : 0<r)
    (hs : s^2≤r^2/4) : sphere (0:ℂ) r ≃ₜ innerBoundary c s r := by
  haveI : CompactSpace (sphere (0:ℂ) r) := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact ((innerBoundaryParam_cont c s r hc hr hs).isClosedEmbedding
    (innerBoundaryParam_inj c s r hc hr hs)).isEmbedding.toHomeomorphOfSurjective
    (innerBoundaryParam_surj c s r hc hr hs)

#print axioms innerBoundaryParam_inj
#print axioms innerBoundaryParam_surj
#print axioms actualInnerBoundaryHomeo
end ThomasYauInner
