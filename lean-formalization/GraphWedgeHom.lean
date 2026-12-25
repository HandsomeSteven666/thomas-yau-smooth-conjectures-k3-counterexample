import GraphInverse
import Mathlib.Topology.CompactOpen
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open Set
def petalSpeed (u t : unitInterval) : unitInterval :=
  ⟨min ((1+(u:ℝ))*(t:ℝ)) 1, le_min (mul_nonneg (by linarith [u.property.1]) t.property.1) zero_le_one, min_le_right _ _⟩
theorem petalSpeed_cont : Continuous (fun p : unitInterval × unitInterval => petalSpeed p.1 p.2) := by
  unfold petalSpeed
  apply Continuous.subtype_mk
  fun_prop
theorem petalSpeed_zero (u : unitInterval) : petalSpeed u 0=0 := by
  apply Subtype.ext
  simp [petalSpeed]
theorem petalSpeed_one (u : unitInterval) : petalSpeed u 1=1 := by
  apply Subtype.ext
  change min ((1+(u:ℝ))*1) 1=1
  exact min_eq_right (by linarith [u.property.1])
theorem petalSpeed_start (t : unitInterval) : petalSpeed 0 t=t := by
  apply Subtype.ext
  simpa [petalSpeed] using min_eq_left t.property.2
def speedParam (u : unitInterval) (p : PetalParams) : ActualBouquet :=
  petalMk (p.1,petalSpeed u p.2)
theorem speedParam_center (u : unitInterval) (p : PetalParams) (hp : petalCenter p) :
    speedParam u p=petalOrigin := by
  apply (petalMk_eq_center _).mpr
  rcases hp with hp|hp|hp
  · exact Or.inl hp
  · right; left
    rw [hp,petalSpeed_zero]
  · right; right
    rw [hp,petalSpeed_one]
def wedgeHom (p : unitInterval × ActualBouquet) : ActualBouquet :=
  Quotient.lift (speedParam p.1) (fun x y h => by
    rcases h with rfl|h
    · rfl
    · rw [speedParam_center _ _ h.1,speedParam_center _ _ h.2]) p.2
theorem wedgeHom_cont : Continuous wedgeHom := by
  apply (isQuotientMap_quotient_mk' (s:=petalSetoid)).continuous_lift_prod_right
  change Continuous (fun p : unitInterval × PetalParams => speedParam p.1 p.2)
  apply continuous_quot_mk.comp
  exact (continuous_fst.comp continuous_snd).prodMk
    (petalSpeed_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
theorem wedgeHom_start (z : ActualBouquet) : wedgeHom (0,z)=z := by
  refine Quotient.inductionOn z ?_
  intro p
  change petalMk (p.1,petalSpeed 0 p.2)=petalMk p
  rw [petalSpeed_start]
theorem wedgeHom_finish (z : ActualBouquet) :
    wedgeHom (1,z)=collapseHorizontal (expandPetals z) := by
  induction z using Quotient.inductionOn with
  | h p =>
    rcases p with ⟨i,t⟩
    change wedgeHom (1,petalMk (i,t))=collapseHorizontal (expandPetals (petalMk (i,t)))
    rw [collapse_expand_petal]
    change petalMk (i,petalSpeed 1 t)=_
    congr 1
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change min ((1+1)*(t:ℝ)) 1=min (2*(t:ℝ)) 1
    norm_num
def wedgeSideHomotopy : ContinuousMap.Homotopy (ContinuousMap.id ActualBouquet)
    ((⟨collapseHorizontal,collapseHorizontal_cont⟩ : C(SixEdgeGraph,ActualBouquet)).comp (⟨expandPetals,expandPetals_cont⟩ : C(ActualBouquet,SixEdgeGraph))) where
  toFun := wedgeHom
  continuous_toFun := wedgeHom_cont
  map_zero_left := wedgeHom_start
  map_one_left := wedgeHom_finish
#print axioms wedgeHom_cont
#print axioms wedgeSideHomotopy
end ThomasYauProjection
end
