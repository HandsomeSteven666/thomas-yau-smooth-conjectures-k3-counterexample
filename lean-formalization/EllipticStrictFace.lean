import EllipticFaceCells
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def strictBase (p : ℝ × ℝ) : Prop :=
  (∀ i : Fin 3, 0<baryCoord i p) ∨
    ∃ i : Fin 3, baryCoord i p<0 ∧ ∀ j : Fin 3, j≠i → baryCoord i p<baryCoord j p

theorem simplex_bary_nonneg (p : ℝ × ℝ) (hp : p∈triangleSimplex) (i : Fin 3) :
    0≤baryCoord i p := by
  fin_cases i <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith [hp.1,hp.2.1,hp.2.2]

theorem strictBase_not_inner (p : ℝ × ℝ) (hp : strictBase p) (i : Fin 3) : p∉innerEdge i := by
  intro h
  rcases hp with hpos|⟨j,hn,_⟩
  · exact (ne_of_gt (hpos i)) h.2
  · exact (not_lt_of_ge (simplex_bary_nonneg p h.1 j)) hn

theorem outerRay_other_bary (k i : Fin 3) (h : i≠k) (t : ℝ) :
    baryCoord i (outerRay k t) = -t := by
  fin_cases k <;> fin_cases i <;> first | contradiction |
    (norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> ring)

theorem strictBase_not_outer (p : ℝ × ℝ) (hp : strictBase p) (k : Fin 3) (t : ℝ) (ht : 0≤t) :
    p≠outerRay k t := by
  intro he
  subst p
  let i := outerEdgeLeft k
  let j := outerEdgeRight k
  have hi := outerRay_other_bary k i (outerEdgeLeft_ne k) t
  have hj := outerRay_other_bary k j (outerEdgeRight_ne k) t
  rcases hp with hpos|⟨l,hn,hmin⟩
  · have hh := hpos i
    linarith
  · by_cases hl : l=k
    · subst l
      rw [outerRay_bary] at hn
      linarith
    · have hh := outerRay_other_bary k l hl t
      by_cases hli : l=i
      · subst l
        have hval := hmin j (Ne.symm (outerEdgeLeft_ne_right k))
        linarith
      · have hval := hmin i (Ne.symm hli)
        linarith

theorem strictBase_branch_free (c s : ℝ) (hc : 0<c) (hs : s≠0) (p : ℝ × ℝ)
    (hp : strictBase p) : triangleParam c s p ∉ branchValues c s := by
  intro h
  obtain ⟨j,hj⟩ := exists_branchVertex_of_mem c s h
  have he (i : Fin 3) : baryCoord i p=if i=j then 1 else 0 := by
    have hh := actualBaryCoord_vertex c s hc hs i j
    rw [← hj] at hh
    change baryCoord i (triangleInverse c s (triangleParam c s p))=_ at hh
    rwa [show triangleInverse c s (triangleParam c s p)=p from (actualBaryHomeo c s hc hs).symm_apply_apply p] at hh
  rcases hp with hpos|⟨i,hi,_⟩
  · have h := hpos (outerEdgeLeft j)
    rw [he,if_neg (outerEdgeLeft_ne j)] at h
    exact (lt_irrefl _ h)
  · rw [he] at hi
    split at hi <;> linarith

theorem strictBase_avoids_skeleton (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (q : ℝ × ℝ) (hq : strictBase q) (p : OnePoint (Scaled c s))
    (hp : compactEllipticProjection c s p=(triangleParam c s q : OnePoint ℂ)) :
    p∉actualSkeleton c s hc hs := by
  rw [actualSkeleton_closed_edges]
  rintro (h|h)
  · have h' : triangleParam c s q ∈ branchValues c s := by
      change compactEllipticProjection c s p∈compactBranchSet c s at h
      rw [hp] at h
      simpa [compactBranchSet] using h
    exact strictBase_branch_free c s hc.1 hs q hq h'
  · obtain ⟨⟨a,k,b⟩,t,ht⟩ := mem_iUnion.mp h
    have hproj := congrArg (compactEllipticProjection c s) ht
    rw [liftedEdgePoint_proj,hp] at hproj
    cases a
    · change innerEdgePoint c s k t=(triangleParam c s q : OnePoint ℂ) at hproj
      have he : innerEdgeParam k t=q := (actualBaryHomeo c s hc.1 hs).injective (OnePoint.coe_injective hproj)
      exact strictBase_not_inner q hq k (he ▸ innerEdgeParam_mem k t)
    · change outerEdgePoint c s hc.1 hs k t=(triangleParam c s q : OnePoint ℂ) at hproj
      have he : (actualBaryHomeo c s hc.1 hs).onePointCongr (outerEdgeParam k t)=
        (actualBaryHomeo c s hc.1 hs).onePointCongr (q : OnePoint (ℝ × ℝ)) := hproj
      have he' := (actualBaryHomeo c s hc.1 hs).onePointCongr.injective he
      by_cases h0 : t.val=0
      · simp [outerEdgeParam,h0] at he'
      · have htu : 0<t.val := lt_of_le_of_ne t.property.1 (Ne.symm h0)
        have hnon : 0≤t.val⁻¹-1 := sub_nonneg.mpr ((one_le_inv₀ htu).mpr t.property.2)
        have hfin : (outerRay k (t.val⁻¹-1) : OnePoint (ℝ × ℝ)) = (q : OnePoint (ℝ × ℝ)) := by
          simpa [outerEdgeParam,h0] using he'
        exact strictBase_not_outer q hq k _ hnon (OnePoint.coe_injective hfin).symm

def innerWitnessBary : ℝ × ℝ := (1/3,1/3)
def outerWitnessBary (i : Fin 3) : ℝ × ℝ := if i=0 then (1,1) else if i=1 then (-1,1) else (1,-1)

theorem innerWitness_strict : strictBase innerWitnessBary := by
  left
  intro i
  fin_cases i <;> norm_num [innerWitnessBary,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem outerWitness_strict (i : Fin 3) : strictBase (outerWitnessBary i) := by
  right
  refine ⟨i,?_,?_⟩
  · fin_cases i <;> norm_num [outerWitnessBary,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  · intro j hj
    fin_cases i <;> fin_cases j <;> first | contradiction |
      norm_num [outerWitnessBary,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem actual_open_face_nonempty (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    (openFaceCell c s hc hs f).Nonempty := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none =>
    let x : branchTriangle c s := ⟨triangleParam c s innerWitnessBary,
      triangleParam_mem c s hc.1 hs _ (by norm_num [innerWitnessBary,triangleSimplex])⟩
    let t := (triangleHomeo c s hc.1 hs).symm x
    refine ⟨innerLift c s b x,⟨⟨t,?_⟩,?_⟩⟩
    · simp [facePoint,t]
    · apply strictBase_avoids_skeleton c s hc hs innerWitnessBary innerWitness_strict
      exact innerLift_projection c s b x
  | some i =>
    have hi : outerWitnessBary i∈outerBaryFace i := by
      constructor
      · fin_cases i <;> norm_num [outerWitnessBary,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
      · intro j
        fin_cases i <;> fin_cases j <;> norm_num [outerWitnessBary,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
    let x : actualOuterCompact c s i := ⟨(triangleParam c s (outerWitnessBary i) : OnePoint ℂ),
      Or.inl ⟨_,⟨_,hi,rfl⟩,rfl⟩⟩
    let t := (actualOuterFaceHomeo c s hc.1 hs i).symm x
    refine ⟨exteriorLift c s i b x,⟨⟨t,?_⟩,?_⟩⟩
    · simp [facePoint,t]
    · apply strictBase_avoids_skeleton c s hc hs (outerWitnessBary i) (outerWitness_strict i)
      exact exteriorLift_projection c s i b x

#print axioms strictBase_avoids_skeleton
#print axioms actual_open_face_nonempty

theorem twelve_distinct_actual_open_edges (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    (range (openEdgeCell c s hc hs)).ncard=12 := by
  have hinj : Function.Injective (openEdgeCell c s hc hs) := by
    intro e f h
    by_contra hne
    obtain ⟨z,hz⟩ := actual_open_edges_nonempty c s hc hs e
    exact Set.disjoint_left.mp (actual_open_edges_disjoint c s hc hs e f hne) hz (h ▸ hz)
  rw [← image_univ,ncard_image_of_injective _ hinj,Set.ncard_univ,Nat.card_eq_fintype_card,twelve_edge_labels]

theorem eight_distinct_actual_open_faces (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    (range (openFaceCell c s hc hs)).ncard=8 := by
  have hinj : Function.Injective (openFaceCell c s hc hs) := by
    intro e f h
    by_contra hne
    obtain ⟨z,hz⟩ := actual_open_face_nonempty c s hc hs e
    exact Set.disjoint_left.mp (actual_open_faces_disjoint c s hc hs e f hne) hz (h ▸ hz)
  rw [← image_univ,ncard_image_of_injective _ hinj,Set.ncard_univ,Nat.card_eq_fintype_card,eight_face_labels]

#print axioms twelve_distinct_actual_open_edges
#print axioms eight_distinct_actual_open_faces
end ThomasYauInner
