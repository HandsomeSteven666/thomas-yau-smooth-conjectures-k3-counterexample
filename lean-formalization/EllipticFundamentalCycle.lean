import EllipticBoundaryExact
open scoped BigOperators
open Set Classical
noncomputable section
namespace ThomasYauInner

theorem selected_edge_incident (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (f : FaceLabel) (l : Fin 3) :
    f=edgeLeftFace (faceBoundaryEdge c s hc hs f l) ∨
    f=edgeRightFace c s hc hs (faceBoundaryEdge c s hc hs f l) := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none => exact Or.inl rfl
  | some i =>
    by_cases hl : l=0
    · right
      simp [faceBoundaryEdge,hl,edgeRightFace]
    · let k := if l=1 then outerEdgeLeft i else outerEdgeRight i
      have hik : i≠k := by dsimp [k]; split <;> first | exact Ne.symm (outerEdgeLeft_ne i) | exact Ne.symm (outerEdgeRight_ne i)
      by_cases hi : i=outerEdgeLeft k
      · left
        change (some i,b)=edgeLeftFace (if l=0 then _ else (true,k,if i=outerEdgeLeft k then b else (outerSheetPair c s hc hs k).symm b))
        rw [if_neg hl,if_pos hi]
        exact congrArg (fun x : Fin 3 => (some x,b)) hi
      · right
        have hir := (outer_index_dichotomy i k hik).resolve_left hi
        change (some i,b)=edgeRightFace c s hc hs (if l=0 then _ else (true,k,if i=outerEdgeLeft k then b else (outerSheetPair c s hc hs k).symm b))
        rw [if_neg hl,if_neg hi]
        simp only [edgeRightFace,Prod.fst,Prod.snd,if_true,Equiv.apply_symm_apply]
        rw [← hir]

theorem selected_edge_left_exists (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    ∃ l, faceBoundaryEdge c s hc hs (edgeLeftFace e) l=e := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · exact ⟨k,rfl⟩
  · let i := outerEdgeLeft k
    have hki : k≠i := Ne.symm (outerEdgeLeft_ne k)
    rcases outer_index_dichotomy k i hki with h1|h2
    · refine ⟨1,?_⟩
      change (true,outerEdgeLeft i, if i=outerEdgeLeft (outerEdgeLeft i) then b else
        (outerSheetPair c s hc hs (outerEdgeLeft i)).symm b)=(true,k,b)
      rw [← h1,if_pos rfl]
    · refine ⟨2,?_⟩
      change (true,outerEdgeRight i, if i=outerEdgeLeft (outerEdgeRight i) then b else
        (outerSheetPair c s hc hs (outerEdgeRight i)).symm b)=(true,k,b)
      rw [← h2,if_pos rfl]

theorem selected_edge_right_exists (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    ∃ l, faceBoundaryEdge c s hc hs (edgeRightFace c s hc hs e) l=e := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · refine ⟨0,?_⟩
    change (false,k,(innerSheetPair c s hc hs k).symm (innerSheetPair c s hc hs k b))=(false,k,b)
    rw [Equiv.symm_apply_apply]
  · let i := outerEdgeRight k
    have hki : k≠i := Ne.symm (outerEdgeRight_ne k)
    have hi : i≠outerEdgeLeft k := Ne.symm (outerEdgeLeft_ne_right k)
    rcases outer_index_dichotomy k i hki with h1|h2
    · refine ⟨1,?_⟩
      change (true,outerEdgeLeft i, if i=outerEdgeLeft (outerEdgeLeft i) then outerSheetPair c s hc hs k b else
        (outerSheetPair c s hc hs (outerEdgeLeft i)).symm (outerSheetPair c s hc hs k b))=(true,k,b)
      rw [← h1,if_neg hi,Equiv.symm_apply_apply]
    · refine ⟨2,?_⟩
      change (true,outerEdgeRight i, if i=outerEdgeLeft (outerEdgeRight i) then outerSheetPair c s hc hs k b else
        (outerSheetPair c s hc hs (outerEdgeRight i)).symm (outerSheetPair c s hc hs k b))=(true,k,b)
      rw [← h2,if_neg hi,Equiv.symm_apply_apply]

def edgeCoarse (e : EdgeLabel) : Bool × Fin 3 := (e.1,e.2.1)

theorem selected_edge_coarse (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) (l : Fin 3) :
    edgeCoarse (faceBoundaryEdge c s hc hs f l)=edgeCoarse (faceBoundaryBaseEdge f.1 l) := by
  obtain ⟨a,b⟩ := f
  cases a with
  | none => rfl
  | some i => fin_cases l <;> rfl

theorem base_edge_coarse_inj (a : Option (Fin 3)) :
    Function.Injective (fun l => edgeCoarse (faceBoundaryBaseEdge a l)) := by
  intro l j h
  cases a with
  | none => exact congrArg Prod.snd h
  | some i =>
    fin_cases i <;> fin_cases l <;> fin_cases j <;> first | rfl |
      (exfalso; revert h; decide)

theorem faceBoundaryEdge_inj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    Function.Injective (faceBoundaryEdge c s hc hs f) := by
  intro l j h
  have he := congrArg edgeCoarse h
  rw [selected_edge_coarse,selected_edge_coarse] at he
  exact base_edge_coarse_inj f.1 he

theorem edge_faces_distinct (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    edgeLeftFace e≠edgeRightFace c s hc hs e := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · simp [edgeLeftFace,edgeRightFace]
  · intro h
    have he := congrArg Prod.fst h
    exact outerEdgeLeft_ne_right k (Option.some.inj he)

theorem faceGenerator_incidence (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) (e : EdgeLabel) :
    cellularFaceGenerator c s hc hs f e =
      if f=edgeLeftFace e ∨ f=edgeRightFace c s hc hs e then
        orientedIncidence (faceBaseLabel f) (edgeFirstLabel e) (edgeLastLabel e) else 0 := by
  unfold cellularFaceGenerator
  by_cases hf : f=edgeLeftFace e ∨ f=edgeRightFace c s hc hs e
  · rw [if_pos hf]
    obtain ⟨l,hl⟩ : ∃ l, faceBoundaryEdge c s hc hs f l=e := by
      rcases hf with rfl|rfl
      · exact selected_edge_left_exists c s hc hs e
      · exact selected_edge_right_exists c s hc hs e
    rw [Finset.sum_eq_single l]
    · simp [hl,faceBoundarySign]
    · intro j hj hne
      have hneq : e≠faceBoundaryEdge c s hc hs f j := by
        intro h
        exact hne (faceBoundaryEdge_inj c s hc hs f (h.symm.trans hl.symm))
      rw [if_neg hneq]
    · simp
  · rw [if_neg hf]
    apply Finset.sum_eq_zero
    intro l _
    apply if_neg
    intro h
    exact hf (h ▸ selected_edge_incident c s hc hs f l)

theorem faceGenerator_sum_zero (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    ∑ f : FaceLabel, cellularFaceGenerator c s hc hs f e=0 := by
  have h (f : FaceLabel) :
      cellularFaceGenerator c s hc hs f e =
        (if f=edgeLeftFace e then orientedIncidence (faceBaseLabel f) (edgeFirstLabel e) (edgeLastLabel e) else 0) +
        (if f=edgeRightFace c s hc hs e then orientedIncidence (faceBaseLabel f) (edgeFirstLabel e) (edgeLastLabel e) else 0) := by
    rw [faceGenerator_incidence]
    by_cases h1 : f=edgeLeftFace e <;> by_cases h2 : f=edgeRightFace c s hc hs e <;>
      simp [h1,h2,edge_faces_distinct c s hc hs e,Ne.symm (edge_faces_distinct c s hc hs e)]
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]
  rw [(actual_edge_face_signs c s hc hs e).1]
  ring

theorem actual_fundamental_chain_cycle (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    cellularD2 c s hc hs (fun _ => 1)=0 := by
  funext e
  simp only [cellularD2,one_mul,Pi.zero_apply]
  exact faceGenerator_sum_zero c s hc hs e

#print axioms faceGenerator_incidence
#print axioms actual_fundamental_chain_cycle

theorem cellularD2_edge_formula (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (u : FaceChain) (e : EdgeLabel) :
    cellularD2 c s hc hs u e =
      orientedIncidence (faceBaseLabel (edgeLeftFace e)) (edgeFirstLabel e) (edgeLastLabel e) *
        (u (edgeLeftFace e) - u (edgeRightFace c s hc hs e)) := by
  have h (f : FaceLabel) :
      u f * cellularFaceGenerator c s hc hs f e =
        (if f=edgeLeftFace e then u f * orientedIncidence (faceBaseLabel f) (edgeFirstLabel e) (edgeLastLabel e) else 0) +
        (if f=edgeRightFace c s hc hs e then u f * orientedIncidence (faceBaseLabel f) (edgeFirstLabel e) (edgeLastLabel e) else 0) := by
    rw [faceGenerator_incidence]
    by_cases h1 : f=edgeLeftFace e <;> by_cases h2 : f=edgeRightFace c s hc hs e <;>
      simp [h1,h2,edge_faces_distinct c s hc hs e,Ne.symm (edge_faces_distinct c s hc hs e)]
  unfold cellularD2
  simp_rw [h]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.sum_ite_eq']
  simp only [Finset.mem_univ,if_true]
  have he := (actual_edge_face_signs c s hc hs e).1
  rw [show orientedIncidence (faceBaseLabel (edgeRightFace c s hc hs e)) (edgeFirstLabel e) (edgeLastLabel e) =
      -orientedIncidence (faceBaseLabel (edgeLeftFace e)) (edgeFirstLabel e) (edgeLastLabel e) by linarith]
  ring

theorem cellularD2_kernel_iff_adjacent_equal (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (u : FaceChain) :
    cellularD2 c s hc hs u=0 ↔ ∀ e : EdgeLabel, u (edgeLeftFace e)=u (edgeRightFace c s hc hs e) := by
  constructor
  · intro h e
    have he := congrFun h e
    rw [cellularD2_edge_formula,Pi.zero_apply] at he
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (actual_edge_face_signs c s hc hs e).2)
  · intro h
    funext e
    rw [cellularD2_edge_formula,h,sub_self,mul_zero]
    rfl

#print axioms cellularD2_edge_formula
#print axioms cellularD2_kernel_iff_adjacent_equal
end ThomasYauInner
