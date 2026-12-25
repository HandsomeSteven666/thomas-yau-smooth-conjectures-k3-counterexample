import GraphCollapse
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open Set
open ThomasYauClosedPaths
def edgeQ (i : Fin 3) (s : Bool) (t : unitInterval) : SixEdgeGraph :=
  Quotient.mk graphSetoid ((i,s),t)
def thetaStart : SixEdgeGraph := edgeQ 0 false 0
def thetaEnd : SixEdgeGraph := edgeQ 0 true 0
theorem edgeQ_cont (i : Fin 3) (s : Bool) : Continuous (edgeQ i s) :=
  continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
theorem edgeQ_start (i : Fin 3) (s : Bool) : edgeQ i s 0 = edgeQ 0 s 0 := by
  apply Quotient.sound
  exact ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩
theorem edgeQ_end (i : Fin 3) : edgeQ i false 1 = edgeQ i true 1 := by
  apply Quotient.sound
  exact ⟨rfl,Or.inr ⟨rfl,Or.inr rfl⟩⟩
def thetaPath (i : Fin 3) : Path thetaStart thetaEnd :=
  ((pathOf (edgeQ i false) (edgeQ_cont _ _)).cast (edgeQ_start _ _).symm rfl).trans
    ((pathOf (edgeQ i true) (edgeQ_cont _ _)).symm.cast (edgeQ_end _) (edgeQ_start _ _).symm)
def petalPath (i : Fin 3) : Path thetaStart thetaStart :=
  if i=0 then Path.refl thetaStart else (thetaPath i).trans (thetaPath 0).symm
def petalToThetaParam (p : PetalParams) : SixEdgeGraph := petalPath p.1 p.2
theorem petalToThetaParam_cont : Continuous petalToThetaParam := by
  apply continuous_prod_of_discrete_left.mpr
  intro i
  exact (petalPath i).continuous
theorem petalToTheta_center (p : PetalParams) (hp : petalCenter p) :
    petalToThetaParam p=thetaStart := by
  rcases p with ⟨i,t⟩
  rcases hp with hi|ht|ht
  · have h : i=0 := hi
    subst i
    simp [petalToThetaParam,petalPath]
  · have h : t=0 := ht
    subst t
    exact (petalPath i).source
  · have h : t=1 := ht
    subst t
    exact (petalPath i).target
theorem petalToTheta_respects {p q : PetalParams} (h : PetalRel p q) :
    petalToThetaParam p=petalToThetaParam q := by
  rcases h with rfl|h
  · rfl
  · rw [petalToTheta_center _ h.1,petalToTheta_center _ h.2]
def expandPetals : ActualBouquet → SixEdgeGraph :=
  Quotient.lift petalToThetaParam (fun _ _ h => petalToTheta_respects h)
theorem expandPetals_cont : Continuous expandPetals :=
  continuous_quot_lift _ petalToThetaParam_cont
theorem expandPetals_center : expandPetals petalOrigin = thetaStart :=
  petalToTheta_center _ (Or.inl rfl)
theorem collapse_thetaPath (i : Fin 3) (t : unitInterval) :
    collapseHorizontal (thetaPath i t)=petalMk (i,t) := by
  unfold thetaPath
  rw [Path.trans_apply]
  split_ifs with ht
  · change petalMk (thetaParam ((i,false),⟨2*(t:ℝ),_⟩))=petalMk (i,t)
    apply Quotient.sound
    left
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change 2*(t:ℝ)/2=(t:ℝ)
    ring
  · change petalMk (thetaParam ((i,true),unitInterval.symm ⟨2*(t:ℝ)-1,_⟩))=petalMk (i,t)
    apply Quotient.sound
    left
    apply Prod.ext
    · rfl
    apply Subtype.ext
    change 1-(1-(2*(t:ℝ)-1))/2=(t:ℝ)
    ring
theorem collapse_expand_petal (i : Fin 3) (t : unitInterval) :
    collapseHorizontal (expandPetals (petalMk (i,t))) =
      petalMk (i,⟨min (2*(t:ℝ)) 1,by constructor <;> linarith [t.property.1,t.property.2,min_le_left (2*(t:ℝ)) 1,min_le_right (2*(t:ℝ)) 1,le_min (by linarith [t.property.1] : 0 ≤ 2*(t:ℝ)) (by norm_num : (0:ℝ)≤1)]⟩) := by
  change collapseHorizontal (petalPath i t)=_
  by_cases hi : i=0
  · subst i
    simp [petalPath]
    have h0 : collapseHorizontal thetaStart=petalOrigin := (collapseHorizontal_center_iff ((0,false),0)).mpr (Or.inl rfl)
    rw [h0]
    symm
    exact (petalMk_eq_center _).mpr (Or.inl rfl)
  · rw [petalPath,if_neg hi,Path.trans_apply]
    split_ifs with ht
    · rw [collapse_thetaPath]
      congr 1
      apply Prod.ext
      · rfl
      apply Subtype.ext
      change 2*(t:ℝ)=min (2*(t:ℝ)) 1
      rw [min_eq_left (by linarith)]
    · rw [Path.symm_apply]
      simp only [Function.comp_apply]
      rw [collapse_thetaPath]
      rw [(petalMk_eq_center _).mpr (Or.inl rfl)]
      symm
      apply (petalMk_eq_center _).mpr
      right; right
      apply Subtype.ext
      change min (2*(t:ℝ)) 1=1
      exact min_eq_right (by linarith)
#print axioms thetaPath
#print axioms expandPetals_cont
#print axioms collapse_thetaPath
#print axioms collapse_expand_petal
end ThomasYauProjection
end
