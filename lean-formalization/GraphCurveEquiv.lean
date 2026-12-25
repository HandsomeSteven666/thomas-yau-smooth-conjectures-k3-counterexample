import GraphThetaHom
import Mathlib.Topology.Homotopy.Equiv
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open Set
open ThomasYauClosedPaths
def thetaBouquetEquiv : ContinuousMap.HomotopyEquiv SixEdgeGraph ActualBouquet where
  toFun := ⟨collapseHorizontal,collapseHorizontal_cont⟩
  invFun := ⟨expandPetals,expandPetals_cont⟩
  left_inv := ⟨thetaSideHomotopy.symm⟩
  right_inv := ⟨wedgeSideHomotopy.symm⟩
def curveTreeEquiv (c : ℝ) (hc : 0≤c) : ContinuousMap.HomotopyEquiv (Curve c) (Over c (Tree c)) where
  toFun := globalTreeRetract c hc
  invFun := globalTreeIncl c
  left_inv := ⟨(wholeCurve_to_tree c hc).toHomotopy.symm⟩
  right_inv := by
    have h : (globalTreeRetract c hc).comp (globalTreeIncl c)=ContinuousMap.id (Over c (Tree c)) :=
      ContinuousMap.ext (globalTreeRetract_left_inv c hc)
    rw [h]
def actualCurveBouquetEquiv (c : ℝ) (hc : 0<c) : ContinuousMap.HomotopyEquiv (Curve c) ActualBouquet :=
  ((curveTreeEquiv c hc.le).trans (actualGraphHomeo c hc).symm.toHomotopyEquiv).trans thetaBouquetEquiv
theorem actualCurveBouquet_on_edge (c : ℝ) (hc : 0<c) (i : Fin 3) (s : Bool) (t : unitInterval) :
    actualCurveBouquetEquiv c hc (graphEdge c hc.le i s t)=petalMk (thetaParam ((i,s),t)) := by
  let p : Over c (Tree c) := actualGraphParam c hc ((i,s),t)
  have he : globalTreeIncl c p=graphEdge c hc.le i s t := rfl
  change collapseHorizontal ((actualGraphHomeo c hc).symm (globalTreeRetract c hc.le (graphEdge c hc.le i s t)))=_
  rw [← he,globalTreeRetract_left_inv]
  have hp : actualGraphHomeo c hc (Quotient.mk graphSetoid ((i,s),t))=p := rfl
  rw [← hp,(actualGraphHomeo c hc).symm_apply_apply]
  rfl
#print axioms thetaBouquetEquiv
#print axioms curveTreeEquiv
#print axioms actualCurveBouquetEquiv
#print axioms actualCurveBouquet_on_edge
end ThomasYauProjection
end
