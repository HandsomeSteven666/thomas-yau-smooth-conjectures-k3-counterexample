import EllipticLiftedEdgePairing
open Set
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def edgeZero : unitInterval := ⟨0,by norm_num,by norm_num⟩
def edgeOne : unitInterval := ⟨1,by norm_num,by norm_num⟩
def innerEdgeFirst (i : Fin 3) : Fin 3 := if i=0 then 2 else 0
def innerEdgeLast (i : Fin 3) : Fin 3 := if i=1 then 2 else 1

theorem innerEdgePoint_first (c s : ℝ) (i : Fin 3) :
    innerEdgePoint c s i edgeZero = (branchVertex c s (innerEdgeFirst i) : OnePoint ℂ) := by
  apply congrArg (fun z : ℂ => (z : OnePoint ℂ))
  apply Complex.ext <;> fin_cases i <;>
    norm_num [innerEdgePoint,triangleParam,innerEdgeParam,edgeZero,innerEdgeFirst,branchVertex,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,pow_two,Complex.mul_re,Complex.mul_im]

theorem innerEdgePoint_last (c s : ℝ) (i : Fin 3) :
    innerEdgePoint c s i edgeOne = (branchVertex c s (innerEdgeLast i) : OnePoint ℂ) := by
  apply congrArg (fun z : ℂ => (z : OnePoint ℂ))
  apply Complex.ext <;> fin_cases i <;>
    norm_num [innerEdgePoint,triangleParam,innerEdgeParam,edgeOne,innerEdgeLast,branchVertex,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,pow_two,Complex.mul_re,Complex.mul_im]

theorem outerEdgePoint_first (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) :
    outerEdgePoint c s hc hs k edgeZero = OnePoint.infty := by
  simp [outerEdgePoint,outerEdgeParam,edgeZero]

theorem outerEdgePoint_last (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) :
    outerEdgePoint c s hc hs k edgeOne = (branchVertex c s k : OnePoint ℂ) := by
  have h : outerEdgePoint c s hc hs k edgeOne = (triangleParam c s (outerRay k 0) : OnePoint ℂ) := by
    norm_num [outerEdgePoint,outerEdgeParam,edgeOne,actualBaryHomeo]
  rw [h]
  apply congrArg (fun z : ℂ => (z : OnePoint ℂ))
  apply Complex.ext <;> fin_cases k <;>
    norm_num [outerRay,triangleParam,branchVertex,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,pow_two,Complex.mul_re,Complex.mul_im]

/-- Vertex 0 is infinity; the three finite branch vertices have indices 1,2,3.
    The cyclic order here is a coherent orientation of the four base faces. -/
def faceCycle (f : Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  if f=0 then (1,2,3) else if f=1 then (0,3,2) else if f=2 then (0,1,3) else (0,2,1)

def orientedIncidence (f a b : Fin 4) : ℤ :=
  let (x,y,z) := faceCycle f
  if (a,b)=(x,y) ∨ (a,b)=(y,z) ∨ (a,b)=(z,x) then 1
  else if (b,a)=(x,y) ∨ (b,a)=(y,z) ∨ (b,a)=(z,x) then -1 else 0

theorem tetrahedral_faces_reverse (f g a b : Fin 4) (hf : f≠g) (he : a≠b)
    (hfa : f≠a) (hfb : f≠b) (hga : g≠a) (hgb : g≠b) :
    orientedIncidence f a b = -orientedIncidence g a b ∧ orientedIncidence f a b ≠ 0 := by
  fin_cases f <;> fin_cases g <;> fin_cases a <;> fin_cases b <;>
    first | contradiction | decide

/-- Both lifts of each base face use the same cyclic orientation.
    Regardless of the sheet permutation, matching *faces* induce opposite
    orientations along each common labelled edge. -/
def liftedIncidence (f : Fin 4 × Bool) (a b : Fin 4) : ℤ :=
  orientedIncidence f.1 a b

theorem lifted_faces_reverse (f g a b : Fin 4) (e : Bool ≃ Bool) (t : Bool)
    (hf : f≠g) (he : a≠b) (hfa : f≠a) (hfb : f≠b) (hga : g≠a) (hgb : g≠b) :
    liftedIncidence (f,t) a b = -liftedIncidence (g,e t) a b ∧ liftedIncidence (f,t) a b ≠ 0 :=
  tetrahedral_faces_reverse f g a b hf he hfa hfb hga hgb

#print axioms innerEdgePoint_first
#print axioms innerEdgePoint_last
#print axioms outerEdgePoint_first
#print axioms outerEdgePoint_last
#print axioms lifted_faces_reverse

/-- The actual endpoint labels give opposite incidence on every inner/outer
    overlap, using the common parameter rather than an assumed sheet label. -/
theorem actual_inner_edge_reverse (i : Fin 3) (e : Bool ≃ Bool) (b : Bool) :
    liftedIncidence (0,b) (innerEdgeFirst i).succ (innerEdgeLast i).succ =
      -liftedIncidence (i.succ,e b) (innerEdgeFirst i).succ (innerEdgeLast i).succ ∧
    liftedIncidence (0,b) (innerEdgeFirst i).succ (innerEdgeLast i).succ ≠ 0 := by
  fin_cases i <;> simp only [liftedIncidence,Prod.fst] <;> decide

theorem actual_outer_edge_reverse (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (e : Bool ≃ Bool) (b : Bool) :
    liftedIncidence (i.succ,b) 0 k.succ = -liftedIncidence (j.succ,e b) 0 k.succ ∧
    liftedIncidence (i.succ,b) 0 k.succ ≠ 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | (simp only [liftedIncidence,Prod.fst]; decide)

theorem innerEdgePoint_injective (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    Function.Injective (innerEdgePoint c s i) := by
  intro t u h
  apply (innerEdgeHomeo i).injective
  exact Subtype.ext ((actualBaryHomeo c s hc hs).injective (OnePoint.coe_injective h))

theorem outerEdgePoint_injective (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) :
    Function.Injective (outerEdgePoint c s hc hs k) := by
  intro t u h
  apply (outerEdgeHomeo k).injective
  exact Subtype.ext ((actualBaryHomeo c s hc hs).onePointCongr.injective h)

theorem projected_lifted_edge_interval (c s : ℝ) (f : unitInterval → OnePoint (Scaled c s))
    (q : unitInterval → OnePoint ℂ)
    (hf : Continuous f) (hP : ∀ t, compactEllipticProjection c s (f t) = q t)
    (hq : Function.Injective q) :
    Nonempty (unitInterval ≃ₜ range f) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  have hi : Function.Injective f := by
    intro t u h
    exact hq ((hP t).symm.trans ((congrArg _ h).trans (hP u)))
  exact ⟨(hf.isClosedEmbedding hi).isEmbedding.toHomeomorph⟩

theorem actual_inner_lifted_edge_interval (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) (b : Bool) :
    Nonempty (unitInterval ≃ₜ range (innerLift c s b ∘ innerEdgeInput c s hc hs i)) := by
  apply projected_lifted_edge_interval c s _ (innerEdgePoint c s i)
  · exact OnePoint.continuous_coe.comp ((triangleSheet_cont c s hc b).comp
      (((actualBaryHomeo c s hc hs).continuous.comp
      (continuous_subtype_val.comp (innerEdgeHomeo i).continuous)).subtype_mk _))
  · intro t; rfl
  · exact innerEdgePoint_injective c s hc hs i

theorem actual_outer_lifted_edge_interval (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (b : Bool) :
    Nonempty (unitInterval ≃ₜ range (fun t => exteriorLift c s i b
      ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).1⟩)) := by
  apply projected_lifted_edge_interval c s _ (outerEdgePoint c s hc.1 hs k)
  · exact (exteriorLift_cont c s hc hs i b).comp ((outerEdgePoint_cont c s hc.1 hs k).subtype_mk _)
  · intro t; exact exteriorLift_projection c s i b _
  · exact outerEdgePoint_injective c s hc.1 hs k

#print axioms actual_inner_edge_reverse
#print axioms actual_outer_edge_reverse
#print axioms actual_inner_lifted_edge_interval
#print axioms actual_outer_lifted_edge_interval
end ThomasYauInner
