import PrimitivePathIntegral
open scoped Topology BigOperators
noncomputable section
open Set
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def squareRow {c : ℝ} (H : C(unitInterval × unitInterval,Curve c)) (s : unitInterval) :
    C(unitInterval,Curve c) :=
  ⟨fun t => H (s,t),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
def squareCol {c : ℝ} (H : C(unitInterval × unitInterval,Curve c)) (t : unitInterval) :
    C(unitInterval,Curve c) :=
  ⟨fun s => H (s,t),H.continuous.comp (continuous_id.prodMk continuous_const)⟩
def rowPot {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) (s : unitInterval) :
    unitInterval→ℝ := Classical.choose (exists_pathPotential hc (squareRow H s))
def colPot {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) (t : unitInterval) :
    unitInterval→ℝ := Classical.choose (exists_pathPotential hc (squareCol H t))
theorem rowPot_spec {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) (s : unitInterval) :
    IsPathPotential (squareRow H s) (rowPot hc H s) := Classical.choose_spec _
theorem colPot_spec {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) (t : unitInterval) :
    IsPathPotential (squareCol H t) (colPot hc H t) := Classical.choose_spec _
theorem rowPot_zero {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) (s : unitInterval) :
    rowPot hc H s 0=0 := (rowPot_spec hc H s).1
theorem colPot_zero {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) (t : unitInterval) :
    colPot hc H t 0=0 := (colPot_spec hc H t).1
theorem actual_square_cell {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c))
    (a b d e : unitInterval) (hab : a≤b) (hde : d≤e)
    (C : PrimitiveChart c) (hC : H '' (Icc a b ×ˢ Icc d e)⊆C.source) :
    (rowPot hc H b e-rowPot hc H b d)-(rowPot hc H a e-rowPot hc H a d) =
      (colPot hc H e b-colPot hc H e a)-(colPot hc H d b-colPot hc H d a) := by
  have hr (s : unitInterval) (hs : s∈Icc a b) :
      squareRow H s '' Icc d e⊆C.source := by
    rintro p ⟨t,ht,rfl⟩
    exact hC ⟨(s,t),⟨hs,ht⟩,rfl⟩
  have hv (t : unitInterval) (ht : t∈Icc d e) :
      squareCol H t '' Icc a b⊆C.source := by
    rintro p ⟨s,hs,rfl⟩
    exact hC ⟨(s,t),⟨hs,ht⟩,rfl⟩
  have h1 := (rowPot_spec hc H b).2 C d e hde (hr b (right_mem_Icc.mpr hab))
  have h2 := (rowPot_spec hc H a).2 C d e hde (hr a (left_mem_Icc.mpr hab))
  have h3 := (colPot_spec hc H e).2 C a b hab (hv e (right_mem_Icc.mpr hde))
  have h4 := (colPot_spec hc H d).2 C a b hab (hv d (left_mem_Icc.mpr hde))
  change _=chartValue C (H (b,e))-chartValue C (H (b,d)) at h1
  change _=chartValue C (H (a,e))-chartValue C (H (a,d)) at h2
  change _=chartValue C (H (b,e))-chartValue C (H (a,e)) at h3
  change _=chartValue C (H (b,d))-chartValue C (H (a,d)) at h4
  linarith

theorem actual_square_boundary {c : ℝ} (hc : 0<c) (H : C(unitInterval × unitInterval,Curve c)) :
    pathIntegral hc (squareRow H 1)-pathIntegral hc (squareRow H 0) =
      pathIntegral hc (squareCol H 1)-pathIntegral hc (squareCol H 0) := by
  obtain ⟨t,h0,hm,⟨n,he⟩,hs⟩ := primitive_square_partition hc H
  have h1 := he n le_rfl
  let P := rowPot hc H
  let Q := colPot hc H
  have hP0 : ∀ s,P s 0=0 := rowPot_zero hc H
  have hQ0 : ∀ s,Q s 0=0 := colPot_zero hc H
  have hstrip (i : ℕ) : P (t (i+1)) 1-P (t i) 1 =
      (Q 1 (t (i+1))-Q 1 (t i))-(Q 0 (t (i+1))-Q 0 (t i)) := by
    have hsum :
      (∑ j ∈ Finset.range n, ((P (t (i+1)) (t (j+1))-P (t (i+1)) (t j))-
        (P (t i) (t (j+1))-P (t i) (t j)))) =
      ∑ j ∈ Finset.range n, ((Q (t (j+1)) (t (i+1))-Q (t (j+1)) (t i))-
        (Q (t j) (t (i+1))-Q (t j) (t i))) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨C,hC⟩ := hs i j
      exact actual_square_cell hc H _ _ _ _ (hm (Nat.le_succ i)) (hm (Nat.le_succ j)) C hC
    rw [Finset.sum_sub_distrib,
      Finset.sum_range_sub (fun j => P (t (i+1)) (t j)) n,
      Finset.sum_range_sub (fun j => P (t i) (t j)) n,
      Finset.sum_range_sub (fun j => Q (t j) (t (i+1))-Q (t j) (t i)) n,
      h0,h1,hP0,hP0,sub_zero,sub_zero] at hsum
    exact hsum
  have hsum :
      (∑ i ∈ Finset.range n, (P (t (i+1)) 1-P (t i) 1)) =
      ∑ i ∈ Finset.range n, ((Q 1 (t (i+1))-Q 1 (t i))-(Q 0 (t (i+1))-Q 0 (t i))) := by
    exact Finset.sum_congr rfl (fun i hi => hstrip i)
  rw [Finset.sum_range_sub (fun i => P (t i) 1) n,Finset.sum_sub_distrib,
    Finset.sum_range_sub (fun i => Q 1 (t i)) n,
    Finset.sum_range_sub (fun i => Q 0 (t i)) n,h0,h1,hQ0,hQ0,sub_zero,sub_zero] at hsum
  exact hsum

theorem pathIntegral_constant {c : ℝ} (hc : 0<c) (γ : C(unitInterval,Curve c))
    (hγ : ∀ t, γ t=γ 0) : pathIntegral hc γ=0 := by
  apply pathIntegral_eq hc γ (fun _=>0)
  refine ⟨rfl,?_⟩
  intro D a b hab hD
  rw [hγ a,hγ b]
  simp
theorem pathIntegral_homotopy_fixed {c : ℝ} (hc : 0<c)
    (H : C(unitInterval×unitInterval,Curve c))
    (h0 : ∀ s, H (s,0)=H (0,0)) (h1 : ∀ s, H (s,1)=H (0,1)) :
    pathIntegral hc (squareRow H 1)=pathIntegral hc (squareRow H 0) := by
  have h := actual_square_boundary hc H
  have ha := pathIntegral_constant hc (squareCol H 0) h0
  have hb := pathIntegral_constant hc (squareCol H 1) h1
  rw [ha,hb,sub_self] at h
  exact sub_eq_zero.mp h
#print axioms actual_square_cell
#print axioms actual_square_boundary
#print axioms pathIntegral_homotopy_fixed
end ThomasYauPrimitive
end
