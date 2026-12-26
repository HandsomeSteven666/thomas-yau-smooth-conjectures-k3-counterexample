import EllipticLocalSurface
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem compactElliptic_secondCountable (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    SecondCountableTopology (OnePoint (Scaled c s)) := by
  classical
  let X := OnePoint (Scaled c s)
  choose U hU f hf hmem using compactElliptic_local_plane c s hc hs
  let V : X→Set X := fun p => Set.range (f p)
  have hV (p : X) : IsOpen (V p) := (hf p).isOpen_range
  have hcover : (univ : Set X)⊆⋃ p, V p := fun p _ => mem_iUnion.mpr ⟨p,hmem p⟩
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover V hV hcover
  let W : t→Set X := fun p => V p.val
  haveI (p : t) : SecondCountableTopology (W p) :=
    (hf p.val).isEmbedding.toHomeomorph.symm.isEmbedding.secondCountableTopology
  have hW : (⋃ p : t, W p)=univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht (mem_univ x))
    obtain ⟨hit,hix⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hix⟩
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (fun p : t => hV p.val) hW

#print axioms compactElliptic_secondCountable
end ThomasYauInner
