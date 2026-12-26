import EllipticActualEdges
open scoped Topology
open Set
noncomputable section
namespace ThomasYauInner

/-- A branch pairing cannot change on an unbranched connected part of an edge.
    The pairing extends to every endpoint in its closure. -/
theorem edge_pairing_on_closure {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] {s : Set X} (hs : IsPreconnected s)
    {f g₀ g₁ : X → Y} (hf : Continuous f) (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hcover : ∀ x ∈ s, f x = g₀ x ∨ f x = g₁ x)
    (hsep : ∀ x ∈ s, g₀ x ≠ g₁ x) :
    EqOn f g₀ (closure s) ∨ EqOn f g₁ (closure s) := by
  let U := {x | f x ≠ g₁ x}
  let V := {x | f x ≠ g₀ x}
  have hU : IsOpen U := isOpen_ne_fun hf hg₁
  have hV : IsOpen V := isOpen_ne_fun hf hg₀
  have hsuv : s ⊆ U ∪ V := by
    intro x hx
    rcases hcover x hx with h | h
    · exact Or.inl (fun h' => hsep x hx (h.symm.trans h'))
    · exact Or.inr (fun h' => hsep x hx (h'.symm.trans h))
  have hno : ¬ (s ∩ U ∩ V).Nonempty := by
    rintro ⟨x,⟨hx,hu⟩,hv⟩
    exact (hcover x hx).elim hv hu
  by_cases hsu : (s ∩ U).Nonempty
  · left
    apply closure_minimal _ (isClosed_eq hf hg₀)
    intro x hx
    rcases hcover x hx with h | h
    · exact h
    · by_contra hh
      have hsv : (s ∩ V).Nonempty := ⟨x,hx,hh⟩
      obtain ⟨y,hy,huy,hvy⟩ := hs U V hU hV hsuv hsu hsv
      exact hno ⟨y,⟨hy,huy⟩,hvy⟩
  · right
    apply closure_minimal _ (isClosed_eq hf hg₁)
    intro x hx
    by_contra h
    exact hsu ⟨x,hx,h⟩

#print axioms edge_pairing_on_closure

theorem exists_branchVertex_of_mem (c s : ℝ) {x : ℂ} (hx : x ∈ branchValues c s) :
    ∃ i : Fin 3, x = branchVertex c s i := by
  simp only [branchValues,mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with h | h | h
  · exact ⟨0,by rw [h]; simp [branchVertex]⟩
  · exact ⟨1,by simpa [neg_mul,branchVertex]⟩
  · exact ⟨2,by rw [h]; simp [branchVertex,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]⟩

theorem innerEdgeParam_branch_free (c s : ℝ) (hc : 0<c) (hs : s≠0)
    (i : Fin 3) (t : unitInterval) (ht : t.val ∈ Ioo (0:ℝ) 1) :
    triangleParam c s (innerEdgeParam i t) ∉ branchValues c s := by
  intro h
  obtain ⟨j,hj⟩ := exists_branchVertex_of_mem c s h
  let k : Fin 3 := if i=1 then 2 else 1
  have he := (actualBaryCoord_vertex c s hc hs k j)
  rw [← hj] at he
  change baryCoord k (triangleInverse c s (triangleParam c s (innerEdgeParam i t))) = _ at he
  rw [show triangleInverse c s (triangleParam c s (innerEdgeParam i t))=innerEdgeParam i t from (actualBaryHomeo c s hc hs).symm_apply_apply _] at he
  have hk : baryCoord k (innerEdgeParam i t)=t.val := by
    fin_cases i <;> norm_num [k,baryCoord,innerEdgeParam,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide]
  rw [hk] at he
  split at he <;> linarith [ht.1,ht.2]

theorem outerRay_branch_free (c s : ℝ) (hc : 0<c) (hs : s≠0)
    (k : Fin 3) (t : ℝ) (ht : 0<t) :
    triangleParam c s (outerRay k t) ∉ branchValues c s := by
  intro h
  obtain ⟨j,hj⟩ := exists_branchVertex_of_mem c s h
  have he := (actualBaryCoord_vertex c s hc hs k j)
  rw [← hj] at he
  change baryCoord k (triangleInverse c s (triangleParam c s (outerRay k t))) = _ at he
  rw [show triangleInverse c s (triangleParam c s (outerRay k t))=outerRay k t from (actualBaryHomeo c s hc hs).symm_apply_apply _,outerRay_bary] at he
  split at he <;> linarith

#print axioms innerEdgeParam_branch_free
#print axioms outerRay_branch_free

def unitOpen : Set unitInterval := (Subtype.val : unitInterval → ℝ) ⁻¹' Ioo 0 1

theorem image_unitOpen : (Subtype.val : unitInterval → ℝ) '' unitOpen = Ioo 0 1 := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩; exact hy
  · intro hx
    exact ⟨⟨x,hx.1.le,hx.2.le⟩,hx,rfl⟩

theorem unitOpen_preconnected : IsPreconnected unitOpen := by
  apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
  rw [image_unitOpen]
  exact isPreconnected_Ioo

theorem unitOpen_dense : closure unitOpen = univ := by
  ext x
  rw [closure_subtype,image_unitOpen,closure_Ioo (by norm_num : (0:ℝ)≠1)]
  exact iff_true_intro x.property

theorem closed_edge_pairing {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (f g₀ g₁ : unitInterval → Y) (hf : Continuous f) (hg₀ : Continuous g₀) (hg₁ : Continuous g₁)
    (hcover : ∀ x ∈ unitOpen, f x = g₀ x ∨ f x = g₁ x)
    (hsep : ∀ x ∈ unitOpen, g₀ x ≠ g₁ x) :
    f = g₀ ∨ f = g₁ := by
  have h := edge_pairing_on_closure unitOpen_preconnected hf hg₀ hg₁ hcover hsep
  rw [unitOpen_dense] at h
  exact h.imp (fun h => funext (fun x => h (mem_univ x))) (fun h => funext (fun x => h (mem_univ x)))

open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive

/-- Lifts of a common edge can be compared using only their projection and the
    right face's two-sheet cover/intersection. No square-root signs are assumed. -/
theorem right_exterior_edge_pairing (c s : ℝ) (i : Fin 3)
    (f : unitInterval → OnePoint (Scaled c s)) (q : unitInterval → actualOuterCompact c s i)
    (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (hf : Continuous f) (hq : Continuous q)
    (hP : ∀ x, compactEllipticProjection c s (f x) = (q x).val)
    (hreg : ∀ x ∈ unitOpen, (q x).val ∉ compactBranchSet c s) :
    ∃ b : Bool, f = exteriorLift c s i b ∘ q := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  let g (b : Bool) := exteriorLift c s i b ∘ q
  have hg (b : Bool) : Continuous (g b) := (exteriorLift_cont c s hc hs i b).comp hq
  have hv (x : unitInterval) : f x = g true x ∨ f x = g false x := by
    have hm : f x ∈ compactEllipticProjection c s ⁻¹' actualOuterCompact c s i := by
      rw [mem_preimage,hP]; exact (q x).property
    rw [← exteriorLifts_cover] at hm
    rcases hm with ⟨u,hu⟩ | ⟨u,hu⟩
    · have he : u = q x := Subtype.ext ((exteriorLift_projection c s i true u).symm.trans ((congrArg _ hu).trans (hP x)))
      subst u
      exact Or.inl hu.symm
    · have he : u = q x := Subtype.ext ((exteriorLift_projection c s i false u).symm.trans ((congrArg _ hu).trans (hP x)))
      subst u
      exact Or.inr hu.symm
  have hne (x : unitInterval) (hx : x ∈ unitOpen) : g true x ≠ g false x := by
    intro he
    have h : g true x ∈ Set.range (exteriorLift c s i true) ∩ Set.range (exteriorLift c s i false) :=
      ⟨⟨q x,rfl⟩,⟨q x,he.symm⟩⟩
    rw [exteriorLifts_intersection] at h
    exact hreg x hx ((exteriorLift_projection c s i true (q x)) ▸ h.2)
  exact (closed_edge_pairing f (g true) (g false) hf (hg true) (hg false)
    (fun x _ => hv x) hne).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)

#print axioms right_exterior_edge_pairing
end ThomasYauInner
