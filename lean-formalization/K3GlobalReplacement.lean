import K3ReplacementCompact
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauPrimitive ThomasYauCuspFiber
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def chartImage (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (S : Set P) : Set Model :=
  actualDarbouxEmbed e he '' (Subtype.val ⁻¹' S : Set e.target)

theorem chartImage_membership (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (S : Set P) (z : e.target) :
    actualDarbouxEmbed e he z∈chartImage e he S ↔ z.val∈S := by
  constructor
  · rintro ⟨w,hw,heq⟩
    have h := (actualDarbouxEmbed_open e he).injective heq
    simpa [h] using hw
  · intro hz; exact ⟨z,hz,rfl⟩

theorem chartImage_subset_range (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (S : Set P) :
    chartImage e he S⊆Set.range (actualDarbouxEmbed e he) := by
  rintro m ⟨z,_,rfl⟩
  exact ⟨z,rfl⟩

theorem chartImage_compact (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    {S : Set P} (hS : IsCompact S) (hsub : S⊆e.target) : IsCompact (chartImage e he S) := by
  have hpre : IsCompact (Subtype.val ⁻¹' S : Set e.target) := by
    have heq : (Subtype.val : e.target→P) '' (Subtype.val ⁻¹' S)=S :=
      image_preimage_eq_of_subset (by simpa only [Subtype.range_val] using hsub)
    rw [← heq] at hS
    exact IsEmbedding.subtypeVal.isCompact_iff.mpr hS
  exact hpre.image (actualDarbouxEmbed_open e he).continuous

def cutOpen (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (R : ℝ) : Set Model :=
  chartImage e he {p | ‖p.1‖<R^2}

theorem cutOpen_open (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen) (R : ℝ) :
    IsOpen (cutOpen e he R) := by
  unfold cutOpen chartImage
  exact (actualDarbouxEmbed_open e he).isOpenMap _
    ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).preimage continuous_subtype_val)

def globalReplacement (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : ThomasYauClosedPaths.Curve c→ℝ) : Set Model :=
  chartImage e he (replacementSet c s r R a b hc hs G) ∪ (actualCuspFiber 1 \ cutOpen e he R)

theorem globalReplacement_compact (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : ThomasYauClosedPaths.Curve c→ℝ)
    (hK : IsCompact (replacementSet c s r R a b hc hs G))
    (hsub : replacementSet c s r R a b hc hs G⊆e.target) :
    IsCompact (globalReplacement e he c s r R a b hc hs G) :=
  (chartImage_compact e he hK hsub).union ((actualCuspFiber_compact 1 (by norm_num)).diff (cutOpen_open e he R))

theorem globalReplacement_chart (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hdef : ∀ p∈e.source, cuspDefect (e p)=0 ↔ cuspDefect p=0)
    (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : ThomasYauClosedPaths.Curve c→ℝ) (z : e.target) :
    actualDarbouxEmbed e he z∈globalReplacement e he c s r R a b hc hs G ↔
      z.val∈patchedLocal c s r R a b hc hs G := by
  unfold globalReplacement patchedLocal replacementSet
  rw [mem_union,chartImage_membership,mem_diff,actualDarbouxEmbed_cusp e he hdef]
  unfold cutOpen
  rw [chartImage_membership]
  change (_ ∨ (cuspDefect z.val=0 ∧ ¬‖z.val.1‖<R^2)) ↔ _ ∨ z.val∈exteriorPiece R
  simp only [exteriorPiece, mem_setOf_eq, cuspDefect,sub_eq_zero,not_lt]
  tauto

theorem globalReplacement_outside (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : ThomasYauClosedPaths.Curve c→ℝ) {m : Model}
    (hm : m∉Set.range (actualDarbouxEmbed e he)) :
    m∈globalReplacement e he c s r R a b hc hs G ↔ m∈actualCuspFiber 1 := by
  have h1 : m∉chartImage e he (replacementSet c s r R a b hc hs G) :=
    fun h => hm (chartImage_subset_range e he _ h)
  have h2 : m∉cutOpen e he R := fun h => hm (chartImage_subset_range e he _ h)
  simp [globalReplacement,h1,h2]

#print axioms globalReplacement_compact
#print axioms globalReplacement_chart
#print axioms globalReplacement_outside
end ThomasYauCuspChart
