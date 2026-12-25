import PrimitiveTransport
open scoped Topology BigOperators
noncomputable section
open Set
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

def unitClamp (l r t : unitInterval) : unitInterval := max l (min r t)
theorem unitClamp_mono (l r : unitInterval) : Monotone (unitClamp l r) :=
  fun _ _ h => max_le_max_left _ (min_le_min_left _ h)
theorem unitClamp_mem {l r : unitInterval} (h : l≤r) (t : unitInterval) :
    unitClamp l r t∈Icc l r := ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

def pathPotentialSum {c : ℝ} (γ : C(unitInterval,Curve c)) (n : ℕ)
    (t : ℕ→unitInterval) (C : ℕ→PrimitiveChart c) (x : unitInterval) : ℝ :=
  ∑ i ∈ Finset.range n,
    (chartValue (C i) (γ (unitClamp (t i) (t (i+1)) x))-chartValue (C i) (γ (t i)))

theorem clamp_value_sub {f : unitInterval→ℝ} {l r : unitInterval} (h : l≤r) (x : unitInterval) :
    f (unitClamp l r x)-f l=f (min x r)-f (min x l) := by
  by_cases hx : x≤l
  · have hr : x≤r := hx.trans h
    simp [unitClamp,min_eq_right hr,max_eq_left hx,min_eq_left hr,min_eq_left hx]
  · have hl : l≤x := le_of_not_ge hx
    have hm : l≤min r x := le_min h hl
    rw [unitClamp,max_eq_right hm,min_comm r x,min_eq_right hl]

theorem pathPotentialSum_zero {c : ℝ} (γ : C(unitInterval,Curve c)) (n : ℕ)
    (t : ℕ→unitInterval) (C : ℕ→PrimitiveChart c) :
    pathPotentialSum γ n t C 0=0 := by
  unfold pathPotentialSum
  apply Finset.sum_eq_zero
  intro i hi
  simp [unitClamp]

theorem clipped_edge_increment {c : ℝ} (γ : C(unitInterval,Curve c))
    (C D : PrimitiveChart c) (l r a b : unitInterval) (hlr : l≤r) (hab : a≤b)
    (hC : γ '' Icc l r⊆C.source) (hD : γ '' Icc a b⊆D.source) :
    chartValue C (γ (unitClamp l r b))-chartValue C (γ (unitClamp l r a)) =
    chartValue D (γ (unitClamp l r b))-chartValue D (γ (unitClamp l r a)) := by
  by_cases hb : b≤l
  · have ha : a≤l := hab.trans hb
    have hb' : b≤r := hb.trans hlr
    have ha' : a≤r := ha.trans hlr
    simp [unitClamp,min_eq_right hb',min_eq_right ha',max_eq_left hb,max_eq_left ha]
  · by_cases ha : r≤a
    · have hb' : r≤b := ha.trans hab
      simp [unitClamp,min_eq_left ha,min_eq_left hb',max_eq_right hlr]
    · let L := unitClamp l r a
      let R := unitClamp l r b
      have hLR : L≤R := unitClamp_mono l r hab
      have hL : L∈Icc l r := unitClamp_mem hlr a
      have hR : R∈Icc l r := unitClamp_mem hlr b
      have haL : a≤L := by
        change a≤max l (min r a)
        rw [min_eq_right (le_of_not_ge ha)]
        exact le_max_right _ _
      have hRb : R≤b := max_le (le_of_not_ge hb) (min_le_right _ _)
      exact primitive_edge_choice_independent C D γ L R hLR
        ((Set.image_mono (Icc_subset_Icc hL.1 hR.2)).trans hC)
        ((Set.image_mono (Icc_subset_Icc haL hRb)).trans hD)

theorem pathPotentialSum_increment {c : ℝ} (γ : C(unitInterval,Curve c)) (n : ℕ)
    (t : ℕ→unitInterval) (C : ℕ→PrimitiveChart c)
    (ht0 : t 0=0) (ht1 : t n=1) (hm : Monotone t)
    (hC : ∀ i<n, γ '' Icc (t i) (t (i+1))⊆(C i).source)
    (D : PrimitiveChart c) (a b : unitInterval) (hab : a≤b) (hD : γ '' Icc a b⊆D.source) :
    pathPotentialSum γ n t C b-pathPotentialSum γ n t C a=chartValue D (γ b)-chartValue D (γ a) := by
  unfold pathPotentialSum
  rw [← Finset.sum_sub_distrib]
  calc
    _ = ∑ i ∈ Finset.range n, (chartValue D (γ (unitClamp (t i) (t (i+1)) b))-
        chartValue D (γ (unitClamp (t i) (t (i+1)) a))) := by
      apply Finset.sum_congr rfl
      intro i hi
      have he := clipped_edge_increment γ (C i) D (t i) (t (i+1)) a b
        (hm (Nat.le_succ i)) hab (hC i (Finset.mem_range.mp hi)) hD
      linarith
    _ = (∑ i ∈ Finset.range n, (chartValue D (γ (min b (t (i+1))))-chartValue D (γ (min b (t i)))))-
        ∑ i ∈ Finset.range n, (chartValue D (γ (min a (t (i+1))))-chartValue D (γ (min a (t i)))) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i hi
      have hb := clamp_value_sub (f:=fun x => chartValue D (γ x)) (hm (Nat.le_succ i)) b
      have ha := clamp_value_sub (f:=fun x => chartValue D (γ x)) (hm (Nat.le_succ i)) a
      linarith
    _ = _ := by
      rw [Finset.sum_range_sub (fun i => chartValue D (γ (min b (t i)))) n,
        Finset.sum_range_sub (fun i => chartValue D (γ (min a (t i)))) n,ht0,ht1]
      rw [min_eq_left (show b≤(1:unitInterval) from b.property.2),min_eq_left (show a≤(1:unitInterval) from a.property.2)]
      simp

def IsPathPotential {c : ℝ} (γ : C(unitInterval,Curve c)) (P : unitInterval→ℝ) : Prop :=
  P 0=0 ∧ ∀ (D : PrimitiveChart c) (a b : unitInterval), a≤b →
    γ '' Icc a b⊆D.source → P b-P a=chartValue D (γ b)-chartValue D (γ a)

theorem exists_pathPotential {c : ℝ} (hc : 0<c) (γ : C(unitInterval,Curve c)) :
    ∃ P, IsPathPotential γ P := by
  obtain ⟨t,h0,hm,⟨n,he⟩,hs⟩ := primitive_path_partition hc γ
  choose C hC using hs
  exact ⟨pathPotentialSum γ n t C,pathPotentialSum_zero γ n t C,
    fun D a b hab hd => pathPotentialSum_increment γ n t C h0 (he n le_rfl) hm (fun i _ => hC i) D a b hab hd⟩
theorem pathPotential_unique {c : ℝ} (hc : 0<c) (γ : C(unitInterval,Curve c))
    {P Q : unitInterval→ℝ} (hP : IsPathPotential γ P) (hQ : IsPathPotential γ Q) : P=Q := by
  obtain ⟨t,h0,hm,⟨n,he⟩,hs⟩ := primitive_path_partition hc γ
  choose C hC using hs
  have hnodes : ∀ i, P (t i)=Q (t i) := by
    intro i
    induction i with
    | zero => rw [h0,hP.1,hQ.1]
    | succ i ih =>
      have h1 := hP.2 (C i) (t i) (t (i+1)) (hm (Nat.le_succ i)) (hC i)
      have h2 := hQ.2 (C i) (t i) (t (i+1)) (hm (Nat.le_succ i)) (hC i)
      linarith
  funext x
  have hx : ∃ i, x≤t i := ⟨n,by rw [he n le_rfl]; exact x.property.2⟩
  let i := Nat.find hx
  have hi : x≤t i := Nat.find_spec hx
  cases hi0 : i with
  | zero =>
    rw [hi0,h0] at hi
    have hx0 : x=0 := le_antisymm hi x.property.1
    rw [hx0,hP.1,hQ.1]
  | succ k =>
    have hleft : t k≤x := le_of_not_ge (Nat.find_min hx (show k<Nat.find hx by rw [←show i=Nat.find hx from rfl,hi0]; exact Nat.lt_succ_self k))
    have hab : x≤t (k+1) := by simpa [hi0] using hi
    have hc' : γ '' Icc (t k) x⊆(C k).source :=
      (hC k).trans' (Set.image_mono (Icc_subset_Icc le_rfl hab))
    have h1 := hP.2 (C k) (t k) x hleft hc'
    have h2 := hQ.2 (C k) (t k) x hleft hc'
    linarith [hnodes k]

def pathIntegral {c : ℝ} (hc : 0<c) (γ : C(unitInterval,Curve c)) : ℝ :=
  Classical.choose (exists_pathPotential hc γ) 1
theorem pathIntegral_eq {c : ℝ} (hc : 0<c) (γ : C(unitInterval,Curve c))
    (P : unitInterval→ℝ) (hP : IsPathPotential γ P) : pathIntegral hc γ=P 1 := by
  unfold pathIntegral
  rw [pathPotential_unique hc γ (Classical.choose_spec (exists_pathPotential hc γ)) hP]
#print axioms pathPotentialSum_increment
#print axioms exists_pathPotential
#print axioms pathPotential_unique
#print axioms pathIntegral_eq
end ThomasYauPrimitive
end
