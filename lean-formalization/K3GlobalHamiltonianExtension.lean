import K3NormalizedHamiltonian
import Mathlib.Geometry.Manifold.PartitionOfUnity
open scoped Topology ContDiff Manifold
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

-- Euclidean chart extension, with zero prescribed on the actual exterior.
-- This isolates the exact local-cover obligations; it does not posit that
-- the replacement family is a global smooth submanifold.
theorem smooth_prescribed_extension (A : Set (ℝ × P)) (F : ℝ × P → ℝ)
    (hloc : ∀ p : ℝ × P, ∃ U ∈ 𝓝 p, ∃ g : ℝ × P → ℝ,
      ContDiffOn ℝ ∞ g U ∧ ∀ q∈U, q∈A → g q=F q) :
    ∃ H : ℝ × P → ℝ, ContDiff ℝ ∞ H ∧ ∀ q∈A, H q=F q := by
  classical
  let t : ℝ × P → Set ℝ := fun q=>if q∈A then {F q} else univ
  have ht : ∀ q, Convex ℝ (t q) := by
    intro q
    by_cases h : q∈A
    · simp [t,h,convex_singleton]
    · simp [t,h,convex_univ]
  have hh : ∀ p : ℝ × P, ∃ U ∈ 𝓝 p, ∃ g : ℝ × P → ℝ,
      ContMDiffOn 𝓘(ℝ,ℝ × P) 𝓘(ℝ,ℝ) ∞ g U ∧ ∀ q∈U, g q∈t q := by
    intro p
    obtain ⟨U,hU,g,hg,hv⟩ := hloc p
    refine ⟨U,hU,g,hg.contMDiffOn,?_⟩
    intro q hq
    by_cases h : q∈A
    · simp [t,h,hv q hq h]
    · simp [t,h]
  obtain ⟨H,hH⟩ := exists_smooth_forall_mem_convex_of_local 𝓘(ℝ,ℝ × P) ht hh
  refine ⟨H,H.contMDiff.contDiff,?_⟩
  intro q hq
  simpa [t,hq] using hH q

#print axioms smooth_prescribed_extension
end ThomasYauPrimitive
