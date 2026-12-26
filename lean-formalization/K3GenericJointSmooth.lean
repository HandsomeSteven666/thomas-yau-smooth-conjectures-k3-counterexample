import K3GenericSmoothInitial
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped Topology ContDiff NNReal Manifold
open Set Filter Metric Topology
noncomputable section
namespace ThomasYauPrimitive
universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E]

-- Exact time rescaling, even for s<t. Parameter s is a state coordinate
-- with zero derivative. A compact (r,s) cutoff suffices because original
-- V has compact projected spatial support.
def genericTimeRescaleField (V : ℝ × E→E) (t : ℝ) (χ : ℝ × ℝ→ℝ)
    (p : ℝ × (ℝ × E)) : ℝ × E :=
  (0, (χ (p.1,p.2.1)*(p.2.1-t)) • V (t+p.1*(p.2.1-t),p.2.2))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem genericTimeRescale_smooth (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V) (t : ℝ)
    (χ : ℝ × ℝ→ℝ) (hχ : ContDiff ℝ ∞ χ) : ContDiff ℝ ∞ (genericTimeRescaleField V t χ) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E)=>p.1) := contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E)=>p.2.1) := contDiff_fst.comp contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × E)=>p.2.2) := contDiff_snd.comp contDiff_snd
  have ht : ContDiff ℝ ∞ (fun _ : ℝ × (ℝ × E)=>t) := contDiff_const
  have h4 := h2.sub ht
  exact contDiff_const.prodMk (((hχ.comp (h1.prodMk h2)).mul h4).smul
    (hV.comp ((ht.add (h1.mul h4)).prodMk h3)))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
theorem genericTimeRescale_compact (V : ℝ × E→E) (hk : HasCompactSupport V) (t : ℝ)
    (χ : ℝ × ℝ→ℝ) (hχ : HasCompactSupport χ) : HasCompactSupport (genericTimeRescaleField V t χ) := by
  let K := (fun p : (ℝ × ℝ) × E=>(p.1.1,p.1.2,p.2)) ''
    (tsupport χ ×ˢ (Prod.snd '' tsupport V))
  have hK : IsCompact K := (hχ.prod (hk.image continuous_snd)).image
    ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro p hp
  by_contra hn
  have h : (p.1,p.2.1)∉tsupport χ ∨ p.2.2∉Prod.snd '' tsupport V := by
    by_contra h
    push_neg at h
    exact hn ⟨((p.1,p.2.1),p.2.2),⟨h.1,h.2⟩,rfl⟩
  apply hp
  rcases h with h|h
  · have hzero : χ (p.1,p.2.1)=0 := by
      exact not_not.mp (fun hz=>h (subset_closure hz))
    simp [genericTimeRescaleField,hzero]
  · have hzero : V (t+p.1*(p.2.1-t),p.2.2)=0 := by
      exact not_not.mp (fun hz=>h ⟨(t+p.1*(p.2.1-t),p.2.2),subset_closure hz,rfl⟩)
    simp [genericTimeRescaleField,hzero]

theorem genericFlow_smooth_joint (V : ℝ × E→E) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t : ℝ) :
    ContDiff ℝ ∞ (fun p : ℝ × E=>globalBanachFlow V hV hk t p.2 p.1) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc (p.1-1) (p.1+1)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  obtain ⟨J,hJ,hKJ,_⟩ := exists_compact_between hK isOpen_univ (subset_univ _)
  obtain ⟨χ,hχ,hχ0,_⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ,ℝ × ℝ) hK.isClosed hKJ
  have hχs : ContDiff ℝ ∞ (χ : ℝ × ℝ→ℝ) := χ.contMDiff.contDiff
  have hχk : HasCompactSupport (χ : ℝ × ℝ→ℝ) := by
    apply hJ.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hJ.isClosed
    intro q hq
    by_contra h
    exact hq (hχ0 q h)
  let Z := genericTimeRescaleField V t χ
  let hZ := genericTimeRescale_smooth V hV t χ hχs
  let hkZ := genericTimeRescale_compact V hk t χ hχk
  have hsm : ContDiff ℝ ∞ (fun q : ℝ × E=>(globalBanachFlow Z hZ hkZ 0 q 1).2) :=
    contDiff_snd.comp (genericFlow_smooth_forward Z hZ hkZ 0 1 zero_le_one)
  have heq : (fun q : ℝ × E=>globalBanachFlow V hV hk t q.2 q.1) =ᶠ[𝓝 p]
      (fun q : ℝ × E=>(globalBanachFlow Z hZ hkZ 0 q 1).2) := by
    have hO : IsOpen (Ioo (p.1-1) (p.1+1)) := isOpen_Ioo
    have hp : p.1∈Ioo (p.1-1) (p.1+1) := by constructor <;> linarith
    filter_upwards [continuous_fst.continuousAt.tendsto (hO.mem_nhds hp)] with q hq
    let f : ℝ→ℝ × E := fun r=>(q.1,globalBanachFlow V hV hk t q.2 (t+r*(q.1-t)))
    have hf0 : f 0=q := by simp [f,globalBanachFlow_initial]
    have hD (r : ℝ) (hr : r∈Icc (0:ℝ) 1) : HasDerivWithinAt f (Z (r,f r)) (Icc 0 1) r := by
      have hχ1 := hχ.self_of_nhdsSet (r,q.1) (show (r,q.1)∈K from ⟨hr,Ioo_subset_Icc_self hq⟩)
      have hd := globalBanachFlow_deriv V hV hk t q.2 (t+r*(q.1-t))
      have htime : HasDerivAt (fun r : ℝ=>t+r*(q.1-t)) (q.1-t) r := by
        simpa using ((hasDerivAt_id r).mul_const (q.1-t)).const_add t
      have hpath := hd.scomp r htime
      have h := (hasDerivAt_const r q.1).prodMk hpath
      have he : Z (r,f r)=(0,(q.1-t) • V (t+r*(q.1-t),(f r).2)) := by
        change (0,(χ (r,q.1)*(q.1-t)) • V (t+r*(q.1-t),(f r).2))=_
        rw [hχ1,one_mul]
      rw [he]
      exact h.hasDerivWithinAt
    have hu := compactBanach_unique_Icc_left Z hZ hkZ 0 1 f (globalBanachFlow Z hZ hkZ 0 q)
      hD (fun a _=>(globalBanachFlow_deriv Z hZ hkZ 0 q a).hasDerivWithinAt)
      (hf0.trans (globalBanachFlow_initial Z hZ hkZ 0 q).symm) ⟨zero_le_one,le_rfl⟩
    have he := congrArg Prod.snd hu
    change globalBanachFlow V hV hk t q.2 (t+1*(q.1-t))=(globalBanachFlow Z hZ hkZ 0 q 1).2 at he
    simpa using he
  exact hsm.contDiffAt.congr_of_eventuallyEq heq

#print axioms genericFlow_smooth_joint
end ThomasYauPrimitive
