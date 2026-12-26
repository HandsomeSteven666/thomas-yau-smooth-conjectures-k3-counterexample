import EllipticVertexMonodromyConnectivity
open Set
noncomputable section
namespace ThomasYauInner

/-- Gauge sheet labels by matching every exterior face to the inner one. -/
def normalizedFaceSheet (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) : Bool :=
  match f.1 with
  | none => f.2
  | some i => (innerSheetPair c s hc hs i).symm f.2

def normalizedOuterPair (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) : Bool ≃ Bool :=
  ((innerSheetPair c s hc hs (outerEdgeLeft k)).trans (outerSheetPair c s hc hs k)).trans
    (innerSheetPair c s hc hs (outerEdgeRight k)).symm

theorem normalized_inner_equal (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) (b : Bool) :
    normalizedFaceSheet c s hc hs (edgeLeftFace (false,k,b)) =
      normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs (false,k,b)) := by
  change b=(innerSheetPair c s hc hs k).symm (innerSheetPair c s hc hs k b)
  rw [Equiv.symm_apply_apply]

theorem normalized_outer_relation (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) (b : Bool) :
    normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs (true,k,b)) =
      normalizedOuterPair c s hc hs k (normalizedFaceSheet c s hc hs (edgeLeftFace (true,k,b))) := by
  change (innerSheetPair c s hc hs (outerEdgeRight k)).symm (outerSheetPair c s hc hs k b)=
    (innerSheetPair c s hc hs (outerEdgeRight k)).symm
      (outerSheetPair c s hc hs k (innerSheetPair c s hc hs (outerEdgeLeft k)
        ((innerSheetPair c s hc hs (outerEdgeLeft k)).symm b)))
  rw [Equiv.apply_symm_apply]

theorem normalized_outer_not_identity (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) :
    ¬ (∀ b, normalizedOuterPair c s hc hs k b=b) := by
  intro h
  let u := normalizedFaceSheet c s hc hs
  have hu (e : EdgeLabel) (he : edgeIncidentVertex e k.succ) :
      u (edgeLeftFace e)=u (edgeRightFace c s hc hs e) := by
    obtain ⟨a,i,b⟩ := e
    cases a
    · exact normalized_inner_equal c s hc hs i b
    · change k.succ=0 ∨ k.succ=i.succ at he
      rcases he with hh|hh
      · exact False.elim (Fin.succ_ne_zero _ hh)
      · have hik := Fin.succ_inj.mp hh
        subst i
        exact ((normalized_outer_relation c s hc hs k b).trans (h _)).symm
  have hfalse : k.succ≠faceBaseLabel (none,false) := Fin.succ_ne_zero _
  have htrue : k.succ≠faceBaseLabel (none,true) := Fin.succ_ne_zero _
  have he := actual_vertex_star_connected_labels c s hc hs k.succ u hu (none,false) (none,true) hfalse htrue
  change false=true at he
  cases he

theorem bool_equiv_nonidentity_flip (e : Bool ≃ Bool) (h : ¬ ∀ b, e b=b) : ∀ b, e b= !b := by
  have ht : e true=false := by
    cases hval : e true
    · rfl
    · exfalso
      apply h
      intro b
      cases b
      · cases hv : e false
        · rfl
        · exact False.elim (Bool.false_ne_true (e.injective (hv.trans hval.symm)))
      · exact hval
  have hf : e false=true := by
    cases hval : e false
    · exact False.elim (Bool.false_ne_true (e.injective (hval.trans ht.symm)))
    · rfl
  intro b
  cases b <;> assumption

theorem normalized_outer_flip (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) (b : Bool) :
    normalizedOuterPair c s hc hs k b= !b :=
  bool_equiv_nonidentity_flip _ (normalized_outer_not_identity c s hc hs k) b

theorem normalized_outer_opposite (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (k : Fin 3) (b : Bool) :
    normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs (true,k,b)) =
      !(normalizedFaceSheet c s hc hs (edgeLeftFace (true,k,b))) := by
  rw [normalized_outer_relation,normalized_outer_flip]

/-- The complete six seam permutations in the canonical normalized labels:
    all three inner/outer seams preserve labels, all three outer/outer
    seams reverse labels. This is forced by actual local geometry. -/
theorem normalized_seam_table (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    normalizedFaceSheet c s hc hs (edgeRightFace c s hc hs e) =
      if e.1 then !(normalizedFaceSheet c s hc hs (edgeLeftFace e))
      else normalizedFaceSheet c s hc hs (edgeLeftFace e) := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · exact (normalized_inner_equal c s hc hs k b).symm
  · exact normalized_outer_opposite c s hc hs k b

#print axioms normalized_outer_flip
#print axioms normalized_seam_table
end ThomasYauInner
