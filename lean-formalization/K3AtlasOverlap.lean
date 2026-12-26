import K3Transitions
import K3SmoothZeroSlice
noncomputable section
open Set Topology ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauTransitions
namespace ThomasYauAtlas

theorem rep_base_ne (p : AllCharts) (h : side p=false ∨ base p≠0)
    (h' : side (swapRepE false p)=false ∨ base (swapRepE false p)≠0) : base p≠0 := by
  intro hz
  have hp := h.resolve_right (not_not_intro hz)
  have hq := h'.resolve_right (by simp [hz])
  simp [hp] at hq

theorem base_ne_overlap (m : Model)
    (h : m∈finiteAffineDomain ∨ m∈finiteYDomain)
    (hi : m∈infinityAffineDomain ∨ m∈infinityYDomain) :
    ∀ p : AllCharts, Quot.mk glue p=m → base p≠0 := by
  intro p hp
  subst m
  apply rep_base_ne p
  · rcases h with h|h
    · exact (preimage_good ⟨p,h⟩).1
    · exact (yPreimage_good ⟨p,h⟩).1
  · rcases hi with h|h
    · exact (preimage_good ⟨swapRepE false p,h⟩).1
    · exact (yPreimage_good ⟨swapRepE false p,h⟩).1

theorem cross_diag_W (m : Model) (hw : m∈finiteAffineDomain) (hy : m∈infinityYDomain) :
    m∈finiteYDomain ∧ m∈infinityAffineDomain := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have h1 := preimage_good ⟨p,hw⟩
  have h2 := yPreimage_good ⟨swapRepE false p,hy⟩
  have hz : (fiber p).2.1≠0 := by
    intro hz
    apply h2.2
    cases p <;> simp [swapRepE,swapChartE,twistFiber,fiber] at hz ⊢ <;> exact Or.inr hz
  have hz' : (fiber (swapRepE false p)).2.2≠0 := by
    cases p <;> simpa [swapRepE,swapChartE,twistFiber,fiber] using h1.2
  exact ⟨⟨p,⟨h1.1,hz⟩,rfl⟩,⟨swapRepE false p,⟨h2.1,hz'⟩,rfl⟩⟩

theorem cross_diag_Y (m : Model) (hy : m∈finiteYDomain) (hw : m∈infinityAffineDomain) :
    m∈finiteAffineDomain ∧ m∈infinityYDomain := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have h1 := yPreimage_good ⟨p,hy⟩
  have h2 := preimage_good ⟨swapRepE false p,hw⟩
  have hz : (fiber p).2.2≠0 := by
    cases p <;> simpa [swapRepE,swapChartE,twistFiber,fiber] using h2.2
  have hz' : (fiber (swapRepE false p)).2.1≠0 := by
    cases p <;> simpa [swapRepE,swapChartE,twistFiber,twistY,fiber,Complex.I_ne_zero] using h1.2
  exact ⟨⟨p,⟨h1.1,hz⟩,rfl⟩,⟨swapRepE false p,⟨h2.1,hz'⟩,rfl⟩⟩

theorem W_last_ne (m : Model) (hw : m∈finiteAffineDomain) (hy : m∈finiteYDomain) :
    (actualWZeroHomeo ⟨m,hw⟩).val.2.2≠0 := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have h1 := preimage_good ⟨p,hw⟩
  have h2 := yPreimage_good ⟨p,hy⟩
  change (actualWZeroHomeo (restrictQuot ⟨p,hw⟩)).val.2.2≠0
  rw [wChart_on_rep]
  unfold tripleW affineY
  dsimp
  apply div_ne_zero (mul_ne_zero ?_ h2.2) h1.2
  split
  · exact one_ne_zero
  · exact pow_ne_zero _ (inv_ne_zero (h1.1.resolve_left ‹_›))

theorem Y_last_ne (m : Model) (hw : m∈finiteAffineDomain) (hy : m∈finiteYDomain) :
    (actualYZeroHomeo ⟨m,hy⟩).val.2.2≠0 := by
  rw [actual_quotient_W_Y m hw hy]
  exact inv_ne_zero (W_last_ne m hw hy)

theorem W_time_ne (m : Model) (hw : m∈finiteAffineDomain) (hi : m∈infinityAffineDomain) :
    (actualWZeroHomeo ⟨m,hw⟩).val.1≠0 := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have hb := base_ne_overlap (Quot.mk glue p) (Or.inl hw) (Or.inl hi) p rfl
  change (actualWZeroHomeo (restrictQuot ⟨p,hw⟩)).val.1≠0
  rw [wChart_on_rep]
  unfold tripleW affineT
  dsimp
  split
  · exact hb
  · exact inv_ne_zero hb

theorem Y_time_ne (m : Model) (hy : m∈finiteYDomain) (hi : m∈infinityYDomain) :
    (actualYZeroHomeo ⟨m,hy⟩).val.1≠0 := by
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  have hb := base_ne_overlap (Quot.mk glue p) (Or.inr hy) (Or.inr hi) p rfl
  change (actualYZeroHomeo (yRestrictQuot ⟨p,hy⟩)).val.1≠0
  rw [yChart_on_rep]
  unfold tripleY affineT
  dsimp
  split
  · exact hb
  · exact inv_ne_zero hb

#print axioms cross_diag_W
#print axioms cross_diag_Y
#print axioms W_last_ne
#print axioms Y_last_ne
#print axioms W_time_ne
#print axioms Y_time_ne
end ThomasYauAtlas
