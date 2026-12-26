import EllipticStrictFace
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def strictTriangle : Set triangleSimplex := {x | 0<x.val.1 ∧ 0<x.val.2 ∧ x.val.1+x.val.2<1}
def triangleInterior₂ (x : ℝ × ℝ) : Prop := 0<x.1 ∧ 0<x.2 ∧ x.1+x.2<1

theorem strictTriangle_strictBase (x : triangleSimplex) (hx : x∈strictTriangle) : strictBase x.val := by
  left
  intro i
  fin_cases i <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith [hx.1,hx.2.1,hx.2.2]

theorem nonstrictTriangle_innerEdge (x : triangleSimplex) (hx : x∉strictTriangle) :
    ∃ i : Fin 3, x.val∈innerEdge i := by
  by_cases h1 : x.val.1=0
  · exact ⟨1,x.property,by simpa [baryCoord] using h1⟩
  by_cases h2 : x.val.2=0
  · exact ⟨2,x.property,by simpa [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] using h2⟩
  have hsum : x.val.1+x.val.2=1 := by
    apply le_antisymm x.property.2.2
    by_contra hh
    apply hx
    exact ⟨lt_of_le_of_ne x.property.1 (Ne.symm h1),lt_of_le_of_ne x.property.2.1 (Ne.symm h2),lt_of_not_ge hh⟩
  exact ⟨0,x.property,by simp [baryCoord]; linarith⟩

theorem outerAffine_min (i : Fin 3) (p : ℝ × ℝ) :
    baryCoord i (outerAffine i p) = (1-p.1-p.2)/3 := by
  fin_cases i <;> norm_num [outerAffine,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] ; ring

theorem outerAffine_other_delta (i j : Fin 3) (hij : i≠j) (p : ℝ × ℝ) :
    baryCoord j (outerAffine i p)-baryCoord i (outerAffine i p) =
      if j=outerEdgeLeft i then p.1 else p.2 := by
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (norm_num [outerAffine,baryCoord,outerEdgeLeft,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] ; ring)

theorem outerAffine_strict (i : Fin 3) (p : ℝ × ℝ)
    (hp : 0<p.1 ∧ 0<p.2 ∧ 1<p.1+p.2) : strictBase (outerAffine i p) := by
  right
  refine ⟨i,?_,?_⟩
  · rw [outerAffine_min]; linarith [hp.2.2]
  · intro j hj
    have h := outerAffine_other_delta i j (Ne.symm hj) p
    split at h <;> linarith [hp.1,hp.2.1]

theorem radialInversion_strict (x : triangleSimplex) (hx : x∈strictTriangle) :
    0<(radialInversion x.val).1 ∧ 0<(radialInversion x.val).2 ∧
      1<(radialInversion x.val).1+(radialInversion x.val).2 := by
  have hr : 0<triangleRadius x.val := by change 0<x.val.1+x.val.2; linarith [hx.1,hx.2.1]
  refine ⟨div_pos hx.1 (sq_pos_of_pos hr),div_pos hx.2.1 (sq_pos_of_pos hr),?_⟩
  change 1<triangleRadius (radialInversion x.val)
  rw [radialInversion_radius _ hr.ne']
  exact (one_lt_inv₀ hr).mpr hx.2.2

theorem outer_projection_formula (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i : Fin 3) (b : Bool) (x : triangleSimplex) (hx : x.val≠0) :
    compactEllipticProjection c s (facePoint c s hc hs (some i,b) x) =
      (triangleParam c s (outerAffine i (radialInversion x.val)) : OnePoint ℂ) := by
  change compactEllipticProjection c s (exteriorLift c s i b (actualOuterFaceHomeo c s hc.1 hs i x))=_
  rw [exteriorLift_projection]
  change (actualBaryHomeo c s hc.1 hs).onePointCongr
    ((outerAffineHomeo i).onePointCongr (exteriorTriangleParam x))=_
  rw [exteriorTriangleParam,if_neg hx]
  rfl

theorem actual_face_strict_inside (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel)
    (x : triangleSimplex) (hx : x∈strictTriangle) :
    facePoint c s hc hs f x∈openFaceCell c s hc hs f := by
  refine ⟨⟨x,rfl⟩,?_⟩
  obtain ⟨a,b⟩ := f
  cases a with
  | none =>
    apply strictBase_avoids_skeleton c s hc hs x.val (strictTriangle_strictBase x hx)
    rfl
  | some i =>
    have hn : x.val≠0 := by intro h; have hh := congrArg Prod.fst h; change x.val.1=0 at hh; linarith [hx.1]
    apply strictBase_avoids_skeleton c s hc hs (outerAffine i (radialInversion x.val))
      (outerAffine_strict i _ (radialInversion_strict x hx))
    exact outer_projection_formula c s hc hs i b x hn

#print axioms actual_face_strict_inside

theorem outerAffine_boundary (i : Fin 3) (p : ℝ × ℝ) (hp : p∈exteriorQuadrant)
    (h : p.1=0 ∨ p.2=0 ∨ p.1+p.2=1) :
    outerAffine i p∈triangleSimplex ∨ ∃ j : Fin 3, i≠j ∧ outerAffine i p∈outerBaryFace j := by
  have hm := (outerAffine_mem i p).mp hp
  rcases h with h1|h2|h3
  · right
    let j := outerEdgeLeft i
    have hd := outerAffine_other_delta i j (Ne.symm (outerEdgeLeft_ne i)) p
    rw [show j=outerEdgeLeft i from rfl,if_pos rfl,h1,sub_eq_zero] at hd
    exact ⟨j,Ne.symm (outerEdgeLeft_ne i),by
      change baryCoord j (outerAffine i p)≤0 ∧ ∀ k, baryCoord j (outerAffine i p)≤baryCoord k (outerAffine i p)
      rw [hd]; exact hm⟩
  · right
    let j := outerEdgeRight i
    have hd := outerAffine_other_delta i j (Ne.symm (outerEdgeRight_ne i)) p
    rw [if_neg (Ne.symm (outerEdgeLeft_ne_right i)),h2,sub_eq_zero] at hd
    exact ⟨j,Ne.symm (outerEdgeRight_ne i),by
      change baryCoord j (outerAffine i p)≤0 ∧ ∀ k, baryCoord j (outerAffine i p)≤baryCoord k (outerAffine i p)
      rw [hd]; exact hm⟩
  · left
    have hz : baryCoord i (outerAffine i p)=0 := by rw [outerAffine_min]; linarith
    have hnon (k : Fin 3) : 0≤baryCoord k (outerAffine i p) := hz ▸ hm.2 k
    exact ⟨by simpa [baryCoord] using hnon 1,by simpa [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] using hnon 2,by
      have h0 := hnon 0
      simp [baryCoord] at h0
      linarith⟩

theorem radialInversion_boundary (x : triangleSimplex) (hn : x.val≠0) (hx : x∉strictTriangle) :
    (radialInversion x.val).1=0 ∨ (radialInversion x.val).2=0 ∨
      (radialInversion x.val).1+(radialInversion x.val).2=1 := by
  by_cases h1 : x.val.1=0
  · exact Or.inl (by simp [radialInversion,h1])
  by_cases h2 : x.val.2=0
  · exact Or.inr (Or.inl (by simp [radialInversion,h2]))
  have hsum : x.val.1+x.val.2=1 := by
    apply le_antisymm x.property.2.2
    by_contra hh
    exact hx ⟨lt_of_le_of_ne x.property.1 (Ne.symm h1),lt_of_le_of_ne x.property.2.1 (Ne.symm h2),lt_of_not_ge hh⟩
  right; right
  change triangleRadius (radialInversion x.val)=1
  rw [radialInversion_radius _ (simplex_radius_pos x hn).ne']
  change (x.val.1+x.val.2)⁻¹=1
  rw [hsum,inv_one]

theorem skeleton_of_innerOuter_base (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i : Fin 3) (q : ℝ × ℝ) (hi : q∈triangleSimplex) (ho : q∈outerBaryFace i)
    (z : OnePoint (Scaled c s)) (hz : compactEllipticProjection c s z=(triangleParam c s q : OnePoint ℂ)) :
    z∈actualSkeleton c s hc hs := by
  have hbase : (triangleParam c s q : OnePoint ℂ)∈actualInnerCompact c s ∩ actualOuterCompact c s i :=
    ⟨⟨_,triangleParam_mem c s hc.1 hs q hi,rfl⟩,Or.inl ⟨_,⟨q,ho,rfl⟩,rfl⟩⟩
  rw [actualInnerOuterEdge_eq c s hc.1 hs,← innerEdgePoint_range c s hc.1 hs] at hbase
  obtain ⟨t,ht⟩ := hbase
  exact actualSkeleton_of_inner_projection c s hc hs i z t (hz.trans ht.symm)

theorem skeleton_of_twoOuter_base (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i j : Fin 3) (hij : i≠j) (q : ℝ × ℝ) (hi : q∈outerBaryFace i) (hj : q∈outerBaryFace j)
    (z : OnePoint (Scaled c s)) (hz : compactEllipticProjection c s z=(triangleParam c s q : OnePoint ℂ)) :
    z∈actualSkeleton c s hc hs := by
  obtain ⟨k,hik,hjk⟩ := remaining_outer_index i j hij
  have hbase : (triangleParam c s q : OnePoint ℂ)∈actualOuterCompact c s i ∩ actualOuterCompact c s j :=
    ⟨Or.inl ⟨_,⟨q,hi,rfl⟩,rfl⟩,Or.inl ⟨_,⟨q,hj,rfl⟩,rfl⟩⟩
  rw [actualOuterOuterEdge_eq c s hc.1 hs i j k hij hik hjk,← outerEdgePoint_range c s hc.1 hs] at hbase
  obtain ⟨t,ht⟩ := hbase
  exact actualSkeleton_of_outer_projection c s hc hs k z t (hz.trans ht.symm)

theorem actual_face_boundary_skeleton (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (x : triangleSimplex) (hx : x∉strictTriangle) :
    facePoint c s hc hs f x∈actualSkeleton c s hc hs := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none =>
    obtain ⟨i,hi⟩ := nonstrictTriangle_innerEdge x hx
    exact skeleton_of_innerOuter_base c s hc hs i x.val x.property
      (by have h : x.val∈triangleSimplex ∩ outerBaryFace i := (inner_outer_intersection i).symm ▸ hi; exact h.2) _ rfl
  | some i =>
    by_cases h0 : x.val=0
    · left
      change compactEllipticProjection c s (exteriorLift c s i b (actualOuterFaceHomeo c s hc.1 hs i x))∈compactBranchSet c s
      rw [exteriorLift_projection]
      change (actualBaryHomeo c s hc.1 hs).onePointCongr ((outerAffineHomeo i).onePointCongr (exteriorTriangleParam x))∈_
      rw [exteriorTriangleParam,if_pos h0]
      exact Or.inr rfl
    · let p := radialInversion x.val
      let q := outerAffine i p
      have hp := radialInversion_mem_exterior x h0
      have hq : q∈outerBaryFace i := (outerAffine_mem i p).mp hp
      have hproj := outer_projection_formula c s hc hs i b x h0
      rcases outerAffine_boundary i p hp (radialInversion_boundary x h0 hx) with he|⟨j,hij,hj⟩
      · exact skeleton_of_innerOuter_base c s hc hs i q he hq _ hproj
      · exact skeleton_of_twoOuter_base c s hc hs i j hij q hq hj _ hproj

theorem openFace_exact_strictImage (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    openFaceCell c s hc hs f=facePoint c s hc hs f '' strictTriangle := by
  ext z
  constructor
  · rintro ⟨⟨x,rfl⟩,hx⟩
    exact ⟨x,by by_contra h; exact hx (actual_face_boundary_skeleton c s hc hs f x h),rfl⟩
  · rintro ⟨x,hx,rfl⟩
    exact actual_face_strict_inside c s hc hs f x hx

#print axioms actual_face_boundary_skeleton
#print axioms openFace_exact_strictImage
end ThomasYauInner
