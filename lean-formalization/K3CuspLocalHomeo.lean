import K3CuspChart
import K3Residue
open scoped Topology
noncomputable section
open Set Filter Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
namespace ThomasYauCuspChart

def cuspSector : Set ℂ := {z | 0<z.re ∧ z.arg∈Ioo (-(Real.pi/12)) (Real.pi/12)}
theorem cuspSector_open : IsOpen cuspSector := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  have h1 := Complex.continuous_re.continuousAt.tendsto (Ioi_mem_nhds hz.1)
  have h2 := (Complex.continuousAt_arg (Or.inl hz.1)).tendsto (Ioo_mem_nhds hz.2.1 hz.2.2)
  filter_upwards [h1,h2] with q hq harg
  exact ⟨hq,harg⟩
theorem cuspSector_one : (1:ℂ)∈cuspSector := by
  simp [cuspSector,Real.pi_pos,show 0<Real.pi/12 by positivity]

def cuspPlaneOpen : Set (ℂ × ℂ) := {p | p∈cuspDomain ∧ cuspT p∈cuspSector}
def cuspActualOpen : Set ZeroW := {p | cuspXy p∈cuspDomain ∧ p.val.1∈cuspSector}
theorem cuspPlaneOpen_open : IsOpen cuspPlaneOpen := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  filter_upwards [cuspDomain_open.mem_nhds hp.1,
      (cuspT_diff p hp.1).continuousAt.tendsto (cuspSector_open.mem_nhds hp.2)] with q hq ht
  exact ⟨hq,ht⟩
theorem cuspActualOpen_open : IsOpen cuspActualOpen := by
  unfold cuspActualOpen
  exact (cuspDomain_open.preimage (by unfold cuspXy; fun_prop : Continuous cuspXy)).inter
    (cuspSector_open.preimage (by fun_prop : Continuous (fun p : ZeroW => p.val.1)))
theorem cuspPlaneOpen_zero : (0:ℂ × ℂ)∈cuspPlaneOpen := by
  refine ⟨cuspDomain_zero,?_⟩
  simpa [cuspT,Complex.one_cpow] using cuspSector_one

def cuspLocalHomeo : cuspPlaneOpen ≃ₜ cuspActualOpen where
  toFun p := ⟨cuspGraph p.val,⟨p.property.1,p.property.2⟩⟩
  invFun q := ⟨cuspXy q.val,⟨q.property.1,by
    have he := cuspGraph_right_inv q.val q.property.2.2.1 q.property.2.2.2.le
    simpa [cuspGraph] using show cuspT (cuspXy q.val)∈cuspSector from by
      change (cuspGraph (cuspXy q.val)).val.1∈cuspSector
      rw [he]; exact q.property.2⟩⟩
  left_inv p := Subtype.ext (cuspXy_left_inv p.val)
  right_inv q := Subtype.ext (cuspGraph_right_inv q.val q.property.2.2.1 q.property.2.2.2.le)
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hh : ContinuousOn cuspGraph cuspPlaneOpen :=
      fun p hp => (cuspGraph_cont p hp.1).continuousWithinAt
    exact continuousOn_iff_continuous_restrict.mp hh
  continuous_invFun := by
    apply Continuous.subtype_mk
    unfold cuspXy
    fun_prop

theorem actual_residue_pullback (k : ℂ) (p : ℂ × ℂ) (u v : ℂ × ℂ)
    (a b : ℂ) :
    k*ThomasYauK3Residue.omegaT (12*(cuspT p)^11) (a,u) (b,v) =
      residueCoeff k p*(u.1*v.2-v.1*u.2) := by
  unfold ThomasYauK3Residue.omegaT ThomasYauK3Residue.dxy residueCoeff
  ring
#print axioms cuspLocalHomeo
#print axioms actual_residue_pullback
end ThomasYauCuspChart
