import EllipticCellularH2
import EllipticRankNullityDomain
import Mathlib.LinearAlgebra.FreeModule.PID
open scoped BigOperators
open Set Classical
noncomputable section
namespace ThomasYauInner

def cellularBoundaryRangeEquiv (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    cellularH1Boundaries c s hc hs ≃ₗ[ℤ] LinearMap.range (cellularD2Linear c s hc hs) := by
  let f : cellularH1Boundaries c s hc hs →ₗ[ℤ] LinearMap.range (cellularD2Linear c s hc hs) :=
    { toFun := fun w => ⟨w.val.val,w.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.range (cellularD2Linear c s hc hs) => z.val) h))
  have hsur : Function.Surjective f := by
    rintro ⟨w,hw⟩
    obtain ⟨u,rfl⟩ := hw
    have hk : (cellularD2Linear c s hc hs) u∈LinearMap.ker cellularD1Linear :=
      cellularD1_D2_zero c s hc hs u
    exact ⟨⟨⟨_,hk⟩,⟨u,rfl⟩⟩,rfl⟩
  exact LinearEquiv.ofBijective f ⟨hi,hsur⟩

theorem actual_cellularH1_finrank (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Module.finrank ℤ (CellularH1 c s hc hs)=2 := by
  have h0 : Module.finrank ℤ (VertexChain ⧸ LinearMap.range cellularD1Linear)=1 := by
    rw [(cellularH0Equiv).finrank_eq,Module.finrank_self]
  have hV : Module.finrank ℤ VertexChain=4 := by rw [Module.finrank_pi]; decide
  have hE : Module.finrank ℤ EdgeChain=12 := by rw [Module.finrank_pi,twelve_edge_labels]
  have hF : Module.finrank ℤ FaceChain=8 := by rw [Module.finrank_pi,eight_face_labels]
  have hR1 : Module.finrank ℤ (LinearMap.range cellularD1Linear)=3 := by
    have h := (LinearMap.range cellularD1Linear).finrank_quotient_add_finrank
    omega
  have hK1 : Module.finrank ℤ (LinearMap.ker cellularD1Linear)=9 := by
    have h := (LinearMap.ker cellularD1Linear).finrank_quotient_add_finrank
    rw [cellularD1Linear.quotKerEquivRange.finrank_eq] at h
    omega
  have hK2 : Module.finrank ℤ (LinearMap.ker (cellularD2Linear c s hc hs))=1 := by
    rw [(cellularH2Equiv c s hc hs).finrank_eq,Module.finrank_self]
  have hR2 : Module.finrank ℤ (LinearMap.range (cellularD2Linear c s hc hs))=7 := by
    have h := (LinearMap.ker (cellularD2Linear c s hc hs)).finrank_quotient_add_finrank
    rw [(cellularD2Linear c s hc hs).quotKerEquivRange.finrank_eq] at h
    omega
  have hB : Module.finrank ℤ (cellularH1Boundaries c s hc hs)=7 := by
    rw [(cellularBoundaryRangeEquiv c s hc hs).finrank_eq,hR2]
  have h := (cellularH1Boundaries c s hc hs).finrank_quotient_add_finrank
  change Module.finrank ℤ (CellularH1 c s hc hs)+_=Module.finrank ℤ (LinearMap.ker cellularD1Linear) at h
  omega

def cellularH1Equiv (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    CellularH1 c s hc hs ≃ₗ[ℤ] (Fin 2→ℤ) := by
  haveI : NoZeroSMulDivisors ℤ (CellularH1 c s hc hs) :=
    ⟨fun h => or_iff_not_imp_left.mpr (fun ha => cellularH1_torsionFree c s hc hs _ ha _ h)⟩
  haveI : Module.Free ℤ (CellularH1 c s hc hs) := Module.free_of_finite_type_torsion_free'
  apply LinearEquiv.ofFinrankEq
  rw [actual_cellularH1_finrank,Module.finrank_pi]
  decide

#print axioms cellularBoundaryRangeEquiv
#print axioms actual_cellularH1_finrank
#print axioms cellularH1Equiv
end ThomasYauInner
