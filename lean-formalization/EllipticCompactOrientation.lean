import EllipticInfinityAtlas
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem finite_infinity_overlap_oriented (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (hss : s^2≤R^2/4) (A : AffineComplexChart c s) (w : A.domain)
    (z : Metric.ball (0:ℂ) (1/R))
    (he : (A.param w : OnePoint (Scaled c s))=(infinityOpenHomeo c s R hc hR hss z).val) :
    ∃ v : (infinityAffineChart c s R hc hR hss).domain, v.val=z.val ∧
      (infinityAffineChart c s R hc hR hss).param v=A.param w ∧
      0<complexJacobianDet (deriv (affineTransition c s A (infinityAffineChart c s R hc hR hss)) w.val) ∧
      0<complexJacobianDet (deriv (affineTransition c s (infinityAffineChart c s R hc hR hss) A) z.val) := by
  have hz : z.val≠0 := by
    intro hz
    have hh : (infinityOpenHomeo c s R hc hR hss z).val=(OnePoint.infty : OnePoint (Scaled c s)) := by
      change ellipticDiskMap c s R hc.1 hR 1 one_ne_zero _=_
      simp [ellipticDiskMap,hz]
    exact OnePoint.coe_ne_infty _ (he.trans hh)
  let v : puncturedInfinityDomain R := ⟨z.val,z.property,hz⟩
  let B := infinityAffineChart c s R hc hR hss
  have hv : B.param v=A.param w := OnePoint.coe_injective ((puncturedInfinity_agrees c s R hc hR hss v).trans he.symm)
  exact ⟨v,rfl,hv,affineTransition_orientation c s A B w v hv.symm,affineTransition_orientation c s B A v w hv⟩

-- A single fixed true infinity chart and all finite affine charts cover the compact surface.
theorem compact_complex_atlas_cover (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (hR : 0<R)
    (hss : s^2≤R^2/4) (p : OnePoint (Scaled c s)) :
    (∃ A : AffineComplexChart c s, ∃ w : A.domain, p=(A.param w : OnePoint (Scaled c s))) ∨
    ∃ z : Metric.ball (0:ℂ) (1/R), p=(infinityOpenHomeo c s R hc hR hss z).val := by
  induction p using OnePoint.rec with
  | infty =>
    let H := infinityOpenHomeo c s R hc hR hss
    have hmem : OnePoint.infty∈infinityOpen c s R := by simp [infinityOpen]
    exact Or.inr ⟨H.symm ⟨_,hmem⟩,by simp [H]⟩
  | coe p =>
    obtain ⟨A,w,hw⟩ := affineComplexChart_cover c s hs p
    exact Or.inl ⟨A,w,congrArg (fun x : Scaled c s => (x : OnePoint (Scaled c s))) hw.symm⟩

theorem compact_affine_overlap_oriented (c s : ℝ) (A B : AffineComplexChart c s)
    (w : A.domain) (v : B.domain)
    (h : (A.param w : OnePoint (Scaled c s))=(B.param v : OnePoint (Scaled c s))) :
    0<complexJacobianDet (deriv (affineTransition c s A B) w.val) :=
  affineTransition_orientation c s A B w v (OnePoint.coe_injective h)

#print axioms finite_infinity_overlap_oriented
#print axioms compact_complex_atlas_cover
#print axioms compact_affine_overlap_oriented
end ThomasYauInner
