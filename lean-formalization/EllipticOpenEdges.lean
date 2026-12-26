import EllipticFaceIntersections
import EllipticProjectionFibres
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def actualVertices (c s : ℝ) : Set (OnePoint (Scaled c s)) :=
  compactEllipticProjection c s ⁻¹' compactBranchSet c s

theorem actualVertices_four (c s : ℝ) (hs : s≠0) : (actualVertices c s).ncard=4 := by
  rw [← compactBranchSet_four c s hs]
  apply Set.ncard_congr (fun z _ => compactEllipticProjection c s z)
  · intro z hz; exact hz
  · intro z w hz hw h
    have hc := fiberProjected_card c s (compactEllipticProjection c s z)
    have hzb : compactEllipticProjection c s z∈compactBranchSet c s := hz
    rw [if_pos hzb,ncard_eq_one] at hc
    obtain ⟨a,ha⟩ := hc
    have hz' : z ∈ fiberProjected c s (compactEllipticProjection c s z) := rfl
    have hw' : w ∈ fiberProjected c s (compactEllipticProjection c s z) := h.symm
    rw [ha,mem_singleton_iff] at hz' hw'
    exact hz'.trans hw'.symm
  · intro z hz
    obtain ⟨x,hx⟩ := compactEllipticProjection_surj c s z
    exact ⟨x,by change compactEllipticProjection c s x∈compactBranchSet c s; rwa [hx],hx⟩

theorem inner_bary_open_unique (i j : Fin 3) (t u : unitInterval) (ht : t ∈ unitOpen) (hu : u ∈ unitOpen)
    (h : innerEdgeParam i t = innerEdgeParam j u) : i=j := by
  change t.val∈Ioo (0:ℝ) 1 at ht
  change u.val∈Ioo (0:ℝ) 1 at hu
  by_contra hneq
  have hpos : 0 < baryCoord j (innerEdgeParam i t) := by
    fin_cases i <;> fin_cases j <;> first | contradiction |
      (norm_num [innerEdgeParam,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]; first | exact ht.1 | exact ht.2)
  rw [h,(innerEdgeParam_mem j u).2] at hpos
  exact (lt_irrefl _ hpos)

theorem outer_bary_open_unique (i j : Fin 3) (t u : ℝ) (ht : 0<t) (hu : 0<u)
    (h : outerRay i t = outerRay j u) : i=j := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  fin_cases i <;> fin_cases j <;> first | rfl |
    (norm_num [outerRay,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂; exfalso; linarith)

theorem inner_outer_bary_open_disjoint (i j : Fin 3) (t : unitInterval) (u : ℝ) (hu : 0<u) :
    innerEdgeParam i t ≠ outerRay j u := by
  intro h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  have ht1 := t.property.1
  have ht2 := t.property.2
  fin_cases i <;> fin_cases j <;>
    (norm_num [innerEdgeParam,outerRay,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂; linarith)

theorem inner_open_edge_unique (c s : ℝ) (hc : 0<c) (hs : s≠0)
    (i j : Fin 3) (t u : unitInterval) (ht : t∈unitOpen) (hu : u∈unitOpen)
    (h : innerEdgePoint c s i t=innerEdgePoint c s j u) : i=j :=
  inner_bary_open_unique i j t u ht hu ((actualBaryHomeo c s hc hs).injective (OnePoint.coe_injective h))

theorem outer_open_edge_unique (c s : ℝ) (hc : 0<c) (hs : s≠0)
    (i j : Fin 3) (t u : unitInterval) (ht : t∈unitOpen) (hu : u∈unitOpen)
    (h : outerEdgePoint c s hc hs i t=outerEdgePoint c s hc hs j u) : i=j := by
  change t.val∈Ioo (0:ℝ) 1 at ht
  change u.val∈Ioo (0:ℝ) 1 at hu
  have he := (actualBaryHomeo c s hc hs).onePointCongr.injective h
  have ht' : 0<t.val⁻¹-1 := sub_pos.mpr ((one_lt_inv₀ ht.1).mpr ht.2)
  have hu' : 0<u.val⁻¹-1 := sub_pos.mpr ((one_lt_inv₀ hu.1).mpr hu.2)
  have hh : (outerRay i (t.val⁻¹-1) : OnePoint (ℝ × ℝ)) = (outerRay j (u.val⁻¹-1) : OnePoint (ℝ × ℝ)) := by
    simpa [outerEdgeParam,ht.1.ne',hu.1.ne'] using he
  exact outer_bary_open_unique i j _ _ ht' hu' (OnePoint.coe_injective hh)

theorem inner_outer_open_edge_disjoint (c s : ℝ) (hc : 0<c) (hs : s≠0)
    (i j : Fin 3) (t u : unitInterval) (hu : u∈unitOpen) :
    innerEdgePoint c s i t ≠ outerEdgePoint c s hc hs j u := by
  intro h
  change u.val∈Ioo (0:ℝ) 1 at hu
  have he : (actualBaryHomeo c s hc hs).onePointCongr (innerEdgeParam i t : OnePoint (ℝ × ℝ)) =
      (actualBaryHomeo c s hc hs).onePointCongr (outerEdgeParam j u) := h
  have hh : (innerEdgeParam i t : OnePoint (ℝ × ℝ))=(outerRay j (u.val⁻¹-1) : OnePoint (ℝ × ℝ)) := by
    simpa [outerEdgeParam,hu.1.ne'] using (actualBaryHomeo c s hc hs).onePointCongr.injective he
  exact inner_outer_bary_open_disjoint i j t _ (sub_pos.mpr ((one_lt_inv₀ hu.1).mpr hu.2)) (OnePoint.coe_injective hh)

#print axioms actualVertices_four
#print axioms inner_open_edge_unique
#print axioms outer_open_edge_unique
#print axioms inner_outer_open_edge_disjoint
end ThomasYauInner
