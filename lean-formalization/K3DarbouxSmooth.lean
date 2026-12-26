import K3ActualDarboux
open scoped ContDiff Topology
open Set Function Metric Filter Topology ThomasYauCuspChart
noncomputable section
namespace ThomasYauCuspChart

theorem wedge_linear_injective (L : P→L[ℂ] P) (a : ℂ) (ha : a≠0)
    (h : ∀ u v, wedge (L u) (L v)=a*wedge u v) : Injective L := by
  intro u v huv
  have hz : L (u-v)=0 := by rw [map_sub,huv,sub_self]
  have hx := h (u-v) (0,1)
  have hy := h (u-v) (1,0)
  rw [hz] at hx hy
  simp [wedge,ha] at hx hy
  apply sub_eq_zero.mp
  exact Prod.ext hx (sub_eq_zero.mpr (sub_eq_zero.mp hy).symm)

theorem residueCoeff_ne (k : ℂ) (hk : k≠0) (p : P) (hp : p∈cuspDomain) :
    residueCoeff k p≠0 := by
  unfold residueCoeff
  exact div_ne_zero (neg_ne_zero.mpr hk) (mul_ne_zero (by norm_num) (pow_ne_zero _ (cuspT_ne_zero p hp)))

theorem weighted_darboux_both_smooth (k : ℂ) (hk : k≠0) (q : ℂ→ℂ)
    (e : PartialHomeomorph P P) (he : e.source⊆cuspPlaneOpen)
    (hm : (e:P→P)=weightedMap q)
    (hs : ContDiffOn ℂ ∞ e e.source)
    (hd : ∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p)
    (hw : ∀ p∈e.source, ∀ u v, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v) :
    ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target := by
  refine ⟨hs,?_⟩
  intro z hz
  have hp := e.map_target hz
  let L := weightedMapD q (e.symm z)
  have hL : Injective L := wedge_linear_injective _ _ (residueCoeff_ne k hk _ (he hp).1) (hw _ hp)
  let D := (LinearEquiv.ofBijective L.toLinearMap ⟨hL,LinearMap.surjective_of_injective hL⟩).toContinuousLinearEquiv
  have hD : (D : P→L[ℂ] P)=L := by apply ContinuousLinearMap.ext; intro x; rfl
  have hd' : HasFDerivAt e (D : P→L[ℂ] P) (e.symm z) := by rw [hm,hD]; exact hd _ hp
  exact (e.contDiffAt_symm hz hd' (hs.contDiffAt (e.open_source.mem_nhds hp))).contDiffWithinAt

theorem actual_darboux_smooth_homeo (k : ℂ) (hk : k≠0) :
    ∃ (q : ℂ→ℂ) (e : PartialHomeomorph P P),
      0∈e.source ∧ 0∈e.target ∧ (e:P→P)=weightedMap q ∧
      e.source⊆cuspPlaneOpen ∧ ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      ∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p ∧
        (cuspDefect (e p)=0 ↔ cuspDefect p=0) ∧
        ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
  obtain ⟨r,g,q,hr,hg0,h⟩ := actual_weighted_fifth_root k hk
  have hq0 := (h 0 (Metric.mem_ball_self hr)).1
  have hd := weightedMap_deriv q (0:P) (by simpa [cuspDefect] using (h 0 (Metric.mem_ball_self hr)).2.1)
  have hstrict := (weightedMap_contdiffAt_zero q r hr (fun z hz => (h z hz).2.1)).hasStrictFDerivAt' hd (by simp)
  rw [← weightedLinearEquiv_eq q hq0] at hstrict
  let e₀ := hstrict.toPartialHomeomorph (weightedMap q)
  have hsrc : (0:P)∈e₀.source := hstrict.mem_toPartialHomeomorph_source
  have hcoe : (e₀:P→P)=weightedMap q := hstrict.toPartialHomeomorph_coe
  let U := cuspPlaneOpen ∩ cuspDefect ⁻¹' Metric.ball (0:ℂ) r
  have hU : IsOpen U := cuspPlaneOpen_open.inter (isOpen_ball.preimage defect_contdiff.continuous)
  have hU0 : (0:P)∈U := ⟨cuspPlaneOpen_zero,by simpa [cuspDefect] using (Metric.mem_ball_self hr : (0:ℂ)∈Metric.ball 0 r)⟩
  let e := e₀.restr U
  have heS : e.source=e₀.source∩U := e₀.restr_source' U hU
  have he0 : (0:P)∈e.source := heS.symm ▸ ⟨hsrc,hU0⟩
  have hce : (e:P→P)=weightedMap q := hcoe
  have ht0 : (0:P)∈e.target := by
    have ht := e.map_source he0
    rw [hce,weightedMap_zero] at ht
    exact ht
  have heU : e.source⊆cuspPlaneOpen := fun p hp=>by rw [heS] at hp; exact hp.2.1
  have hq : ContDiffOn ℂ ∞ q (Metric.ball 0 r) :=
    (show DifferentiableOn ℂ q (Metric.ball 0 r) from fun z hz=>(h z hz).2.1.differentiableWithinAt).contDiffOn isOpen_ball
  have hqd : ContDiffOn ℂ ∞ (fun p=>q (cuspDefect p)) e.source :=
    hq.comp defect_contdiff.contDiffOn (fun p hp=>by rw [heS] at hp; exact hp.2.2)
  have hs : ContDiffOn ℂ ∞ e e.source := by
    rw [hce]
    exact (contDiff_fst.contDiffOn.mul (hqd.pow 2)).prodMk (contDiff_snd.contDiffOn.mul (hqd.pow 3))
  have hdall : ∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p ∧
        (cuspDefect (e p)=0 ↔ cuspDefect p=0) ∧
        ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
    intro p hp
    rw [heS] at hp
    obtain ⟨hn,hd,he⟩ := h (cuspDefect p) hp.2.2
    refine ⟨weightedMap_deriv q p hd,?_ ,?_⟩
    · rw [hce]; exact weightedMap_cusp q p hn
    · intro u v
      rw [weightedMap_wedge,he,scalarResidue_eq]
  obtain ⟨_,ht⟩ := weighted_darboux_both_smooth k hk q e heU hce hs (fun p hp=>(hdall p hp).1) (fun p hp=>(hdall p hp).2.2)
  exact ⟨q,e,he0,ht0,hce,heU,hs,ht,hdall⟩

#print axioms weighted_darboux_both_smooth
#print axioms actual_darboux_smooth_homeo
end ThomasYauCuspChart
