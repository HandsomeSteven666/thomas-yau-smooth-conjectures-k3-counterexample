import EllipticPuncturedPlane
open scoped Topology
open Set Metric Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem actual_punctured_dense (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    closure (actualVertices c s)ᶜ=univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  by_cases hp : p∈actualVertices c s
  · rw [_root_.mem_closure_iff]
    intro W hW hpW
    obtain ⟨N,hN,hpN,he,hconn,hNW⟩ := actual_vertex_punctured_neighbourhood_in c s hc hs p hp W hW hpW
    obtain ⟨z,hz⟩ := hconn.nonempty
    refine ⟨z,hNW hz.1,?_⟩
    intro hv
    exact hz.2 (he ▸ ⟨hz.1,hv⟩)
  · exact subset_closure hp

theorem actual_punctured_preconnected (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    IsPreconnected (actualVertices c s)ᶜ := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  haveI : PathConnectedSpace (OnePoint (Scaled c s)) := compactElliptic_pathConnected c s hc hs
  let S := (actualVertices c s)ᶜ
  intro U V hU hV hcov hUn hVn
  by_contra hnone
  let A := S∩U
  let B := S∩V
  have hAB : A∪B=S := by
    ext z
    constructor
    · rintro (h|h) <;> exact h.1
    · intro hz
      rcases hcov hz with hu|hv
      · exact Or.inl ⟨hz,hu⟩
      · exact Or.inr ⟨hz,hv⟩
  have hclosures : closure A∪closure B=univ := by
    rw [← closure_union,hAB]
    exact actual_punctured_dense c s hc hs
  have hdis : Disjoint (closure A) (closure B) := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    by_cases hp : p∈actualVertices c s
    · obtain ⟨N,hN,hpN,he,hconn,_⟩ := actual_vertex_punctured_neighbourhood_in c s hc hs p hp univ isOpen_univ (mem_univ _)
      have hNs : N \ {p}⊆S := by
        intro z hz hv
        exact hz.2 (he ▸ ⟨hz.1,hv⟩)
      obtain ⟨x,hxN,hxA⟩ := (mem_closure_iff.mp hpA) N hN hpN
      obtain ⟨y,hyN,hyB⟩ := (mem_closure_iff.mp hpB) N hN hpN
      have hx : x∈N \ {p} := ⟨hxN,fun h => hxA.1 (h.symm ▸ hp)⟩
      have hy : y∈N \ {p} := ⟨hyN,fun h => hyB.1 (h.symm ▸ hp)⟩
      obtain ⟨z,hz,hu,hv⟩ := hconn.isPreconnected U V hU hV (fun z hz => hcov (hNs hz))
        ⟨x,hx,hxA.2⟩ ⟨y,hy,hyB.2⟩
      exact hnone ⟨z,hNs hz,hu,hv⟩
    · have hpS : p∈S := hp
      rcases hcov hpS with hu|hv
      · obtain ⟨x,hxU,hxB⟩ := (mem_closure_iff.mp hpB) U hU hu
        exact hnone ⟨x,hxB.1,hxU,hxB.2⟩
      · obtain ⟨x,hxV,hxA⟩ := (mem_closure_iff.mp hpA) V hV hv
        exact hnone ⟨x,hxA.1,hxA.2,hxV⟩
  have hcov' : (univ : Set (OnePoint (Scaled c s)))⊆(closure B)ᶜ ∪ (closure A)ᶜ := by
    intro z _
    by_cases hz : z∈closure B
    · exact Or.inr (fun ha => Set.disjoint_left.mp hdis ha hz)
    · exact Or.inl hz
  obtain ⟨x,hx⟩ := hUn
  obtain ⟨y,hy⟩ := hVn
  have hx' : x∈closure A := subset_closure hx
  have hy' : y∈closure B := subset_closure hy
  obtain ⟨z,_,hzB,hzA⟩ := isPreconnected_univ (closure B)ᶜ (closure A)ᶜ
    isClosed_closure.isOpen_compl isClosed_closure.isOpen_compl hcov'
    ⟨x,mem_univ _,fun h => Set.disjoint_left.mp hdis hx' h⟩
    ⟨y,mem_univ _,fun h => Set.disjoint_left.mp hdis h hy'⟩
  have hz : z∈closure A∪closure B := by rw [hclosures]; trivial
  exact hz.elim hzA hzB

#print axioms actual_punctured_dense
#print axioms actual_punctured_preconnected
end ThomasYauInner
