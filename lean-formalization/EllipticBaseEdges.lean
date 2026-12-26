import EllipticAllFaces
open scoped Topology
noncomputable section
open Set Metric Topology Filter
open Classical
namespace ThomasYauInner

def innerEdge (i : Fin 3) : Set (ℝ × ℝ) := {p | p∈triangleSimplex ∧ baryCoord i p=0}
def outerRay (k : Fin 3) (t : ℝ) : ℝ × ℝ :=
  if k=0 then (-t,-t) else if k=1 then (1+2*t,-t) else (-t,1+2*t)
def outerEdge (k : Fin 3) : Set (OnePoint (ℝ × ℝ)) :=
  (↑) '' (outerRay k '' Ici (0:ℝ)) ∪ {OnePoint.infty}

theorem inner_outer_intersection (i : Fin 3) :
    triangleSimplex ∩ outerBaryFace i=innerEdge i := by
  ext p
  constructor
  · rintro ⟨hp,hface⟩
    refine ⟨hp,le_antisymm hface.1 ?_⟩
    fin_cases i <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      linarith [hp.1,hp.2.1,hp.2.2]
  · rintro ⟨hp,he⟩
    refine ⟨hp,le_of_eq he,fun j => ?_⟩
    rw [he]
    fin_cases j <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
      linarith [hp.1,hp.2.1,hp.2.2]

theorem outer_outer_intersection_finite (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    outerBaryFace i ∩ outerBaryFace j=outerRay k '' Ici (0:ℝ) := by
  ext p
  constructor
  · rintro ⟨hi,hj⟩
    have he : baryCoord i p=baryCoord j p := le_antisymm (hi.2 j) (hj.2 i)
    refine ⟨-baryCoord i p,neg_nonneg.mpr hi.1,?_⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at he hij hik hjk ⊢ <;>
      apply Prod.ext <;> simp <;> linarith
  · rintro ⟨t,ht,rfl⟩
    change 0≤t at ht
    fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num at hij hik hjk
    all_goals
      constructor
      · refine ⟨?_,fun l => ?_⟩
        · norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith [ht]
        · fin_cases l <;> norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith [ht]
      · refine ⟨?_,fun l => ?_⟩
        · norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith [ht]
        · fin_cases l <;> norm_num [outerRay,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith [ht]

theorem compact_outer_outer_intersection (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    outerBaryCompact i ∩ outerBaryCompact j=outerEdge k := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp [outerBaryCompact,outerEdge]
  | coe p =>
    have hh := Set.ext_iff.mp (outer_outer_intersection_finite i j k hij hik hjk) p
    simpa [outerBaryCompact,outerEdge] using hh

theorem compact_inner_outer_intersection (i : Fin 3) :
    ((↑) '' triangleSimplex : Set (OnePoint (ℝ × ℝ))) ∩ outerBaryCompact i =
      (↑) '' innerEdge i := by
  ext p
  induction p using OnePoint.rec with
  | infty => simp [outerBaryCompact]
  | coe p =>
    have hh := Set.ext_iff.mp (inner_outer_intersection i) p
    simpa [outerBaryCompact] using hh

#print axioms compact_inner_outer_intersection
#print axioms compact_outer_outer_intersection
end ThomasYauInner
