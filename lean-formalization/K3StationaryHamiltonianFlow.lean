import K3StationaryExterior
import K3GlobalFieldFlow
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem stationaryHamiltonian_smooth (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (b B : ℝ) :
    ContDiff ℝ ∞ (stationaryHamiltonian H b B) :=
  (exteriorCutoff_smooth b B).mul hH

theorem stationaryHamiltonian_support (H : ℝ × P→ℝ) (b B : ℝ) :
    tsupport (stationaryHamiltonian H b B)⊆tsupport H := by
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_contra hn
  have hzero : H p=0 := by
    by_contra he
    exact hn (subset_closure he)
  exact hp (by simp [stationaryHamiltonian,hzero])

theorem stationaryHamiltonian_compact (H : ℝ × P→ℝ) (hH : HasCompactSupport H) (b B : ℝ) :
    HasCompactSupport (stationaryHamiltonian H b B) :=
  hH.of_isClosed_subset isClosed_closure (stationaryHamiltonian_support H b B)

-- A genuine global ODE flow, with inverse and stationary exterior, for the
-- compactly supported actual prescribed Hamiltonian. Smooth dependence on
-- initial point and invariance of the moving surface are separate obligations.
def stationaryFlow (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H) (b B : ℝ)
    (t s : ℝ) (x : P) : P :=
  globalFieldFlow _ (spatialHamiltonianField_smooth _ (stationaryHamiltonian_smooth H hH b B))
    (spatialHamiltonianField_compact _ (stationaryHamiltonian_compact H hk b B)) t x s

theorem stationaryFlow_deriv (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H) (b B : ℝ)
    (t s : ℝ) (x : P) :
    HasDerivAt (fun u=>stationaryFlow H hH hk b B t u x)
      (spatialHamiltonianField (stationaryHamiltonian H b B) (s,stationaryFlow H hH hk b B t s x)) s :=
  globalFieldFlow_deriv _ _ _ t x s

theorem stationaryFlow_identity (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H) (b B t : ℝ) (x : P) :
    stationaryFlow H hH hk b B t t x=x :=
  globalFieldFlow_initial _ _ _ t x

theorem stationaryFlow_comp (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H) (b B t s u : ℝ) (x : P) :
    stationaryFlow H hH hk b B s u (stationaryFlow H hH hk b B t s x)=stationaryFlow H hH hk b B t u x :=
  globalFieldFlow_comp _ _ _ t s u x

theorem stationaryFlow_bijective (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H) (b B t s : ℝ) :
    Function.Bijective (stationaryFlow H hH hk b B t s) := by
  have hleft : Function.LeftInverse (stationaryFlow H hH hk b B s t) (stationaryFlow H hH hk b B t s) :=
    fun x=>(stationaryFlow_comp H hH hk b B t s t x).trans (stationaryFlow_identity H hH hk b B t x)
  have hright : Function.RightInverse (stationaryFlow H hH hk b B s t) (stationaryFlow H hH hk b B t s) :=
    fun x=>(stationaryFlow_comp H hH hk b B s t s x).trans (stationaryFlow_identity H hH hk b B s x)
  exact ⟨hleft.injective,hright.surjective⟩

theorem stationaryFlow_fixed_exterior (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) (hk : HasCompactSupport H)
    (b B t s : ℝ) (hb : 0≤b) (hbB : b<B) (x : P) (hx : B<‖x.1‖) :
    stationaryFlow H hH hk b B t s x=x := by
  exact congrFun (globalFieldFlow_stationary _
    (spatialHamiltonianField_smooth _ (stationaryHamiltonian_smooth H hH b B))
    (spatialHamiltonianField_compact _ (stationaryHamiltonian_compact H hk b B))
    t x (fun u=>stationaryHamiltonian_field_zero H b B hb hbB (u,x) hx)) s

#print axioms stationaryFlow_deriv
#print axioms stationaryFlow_bijective
#print axioms stationaryFlow_fixed_exterior
end ThomasYauPrimitive
