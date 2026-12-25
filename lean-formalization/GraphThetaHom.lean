import GraphWedgeHom
open scoped Topology
noncomputable section
namespace ThomasYauProjection
open Set
def thetaRate (u t : unitInterval) : ℝ := (1+(u:ℝ))*(t:ℝ)
def thetaSlide (i : Fin 3) (u t : unitInterval) : SixEdgeGraph :=
  if i=0 then (thetaPath 0).extend ((1-(u:ℝ))*(t:ℝ))
  else if thetaRate u t≤1 then (thetaPath i).extend (thetaRate u t)
  else (thetaPath 0).extend (2-thetaRate u t)
theorem thetaRate_cont : Continuous (fun p : unitInterval × unitInterval => thetaRate p.1 p.2) := by
  unfold thetaRate
  fun_prop
theorem thetaSlide_cont (i : Fin 3) :
    Continuous (fun p : unitInterval×unitInterval => thetaSlide i p.1 p.2) := by
  unfold thetaSlide
  by_cases hi : i=0
  · simp only [hi,if_true]
    exact (thetaPath 0).continuous_extend.comp (by fun_prop)
  · simp only [hi,if_false]
    apply Continuous.if_le
    · exact (thetaPath i).continuous_extend.comp thetaRate_cont
    · exact (thetaPath 0).continuous_extend.comp (continuous_const.sub thetaRate_cont)
    · exact thetaRate_cont
    · exact continuous_const
    · intro p h
      rw [h]
      norm_num [Path.extend_one]
theorem thetaSlide_zero (i : Fin 3) (u : unitInterval) : thetaSlide i u 0=thetaStart := by
  by_cases hi : i=0
  · simp [thetaSlide,hi,Path.extend_zero]
  · simp [thetaSlide,hi,thetaRate,Path.extend_zero]
theorem thetaSlide_one (i : Fin 3) (u : unitInterval) :
    thetaSlide i u 1=(thetaPath 0).extend (1-(u:ℝ)) := by
  by_cases hi : i=0
  · simp [thetaSlide,hi]
  · by_cases hu : u=0
    · subst u
      simp [thetaSlide,hi,thetaRate,Path.extend_one]
    · have hp : 0<(u:ℝ) := lt_of_le_of_ne u.property.1 (by intro h; apply hu; exact Subtype.ext h.symm)
      have h : ¬thetaRate u 1≤1 := by
        change ¬ (1+(u:ℝ))*1≤1
        linarith
      rw [thetaSlide,if_neg hi,if_neg h]
      congr 1
      simp [thetaRate]
      ring
theorem thetaSlide_start (i : Fin 3) (t : unitInterval) :
    thetaSlide i 0 t=thetaPath i t := by
  by_cases hi : i=0
  · subst i
    simpa [thetaSlide] using (thetaPath 0).extend_extends' t
  · rw [thetaSlide,if_neg hi]
    have hrate : thetaRate 0 t=(t:ℝ) := by change (1+0)*(t:ℝ)=_; ring
    rw [hrate,if_pos t.property.2]
    exact (thetaPath i).extend_extends' t
theorem thetaSlide_finish (i : Fin 3) (t : unitInterval) :
    thetaSlide i 1 t=petalPath i t := by
  by_cases hi : i=0
  · simp [thetaSlide,petalPath,hi,Path.extend_zero]
  · rw [thetaSlide,if_neg hi,petalPath,if_neg hi,Path.trans_apply]
    have hrate : thetaRate 1 t=2*(t:ℝ) := by change (1+1)*(t:ℝ)=_; ring
    by_cases ht : (t:ℝ)≤1/2
    · rw [dif_pos ht,if_pos (by rw [hrate]; linarith)]
      have hm : thetaRate 1 t ∈ Icc (0:ℝ) 1 := by
        rw [hrate]
        constructor <;> linarith [t.property.1,t.property.2]
      rw [Path.extend_extends (thetaPath i) hm]
      congr 1
      apply Subtype.ext
      exact hrate
    · rw [dif_neg ht,if_neg (by rw [hrate]; linarith)]
      have hm : 2-thetaRate 1 t ∈ Icc (0:ℝ) 1 := by
        rw [hrate]
        constructor <;> linarith [t.property.1,t.property.2]
      rw [Path.extend_extends (thetaPath 0) hm,Path.symm_apply]
      simp only [Function.comp_apply]
      congr 1
      apply Subtype.ext
      change 2-thetaRate 1 t=1-(2*(t:ℝ)-1)
      rw [hrate]
      ring
theorem thetaPath_param (p : SixIntervals) :
    thetaPath p.1.1 (thetaParam p).2 = Quotient.mk graphSetoid p := by
  rcases p with ⟨⟨i,s⟩,t⟩
  unfold thetaPath
  rw [Path.trans_apply]
  cases s with
  | false =>
    have ht : ((thetaParam ((i,false),t)).2:ℝ)≤1/2 := by
      change (t:ℝ)/2≤1/2
      linarith [t.property.2]
    rw [dif_pos ht]
    change edgeQ i false _ = _
    unfold edgeQ
    apply Quotient.sound
    refine ⟨?_,Or.inr ⟨rfl,Or.inl rfl⟩⟩
    apply Subtype.ext
    change 2*((t:ℝ)/2)=(t:ℝ)
    ring
  | true =>
    by_cases ht : ((thetaParam ((i,true),t)).2:ℝ)≤1/2
    · have h1 : t=1 := by
        apply Subtype.ext
        change 1-(t:ℝ)/2≤1/2 at ht
        change (t:ℝ)=1
        linarith [t.property.2]
      subst t
      rw [dif_pos ht]
      change edgeQ i false _ = edgeQ i true 1
      unfold edgeQ
      apply Quotient.sound
      have ht' : (⟨2*((thetaParam ((i,true),1)).2:ℝ),by norm_num [thetaParam]⟩ : unitInterval)=1 := by
        apply Subtype.ext
        norm_num [thetaParam]
      exact ⟨ht',Or.inr ⟨rfl,Or.inr ht'⟩⟩
    · rw [dif_neg ht]
      change edgeQ i true _ = _
      unfold edgeQ
      apply Quotient.sound
      refine ⟨?_,Or.inr ⟨rfl,Or.inl rfl⟩⟩
      apply Subtype.ext
      change 1-(2*(1-(t:ℝ)/2)-1)=(t:ℝ)
      ring
def thetaHomParam (u : unitInterval) (p : SixIntervals) : SixEdgeGraph :=
  thetaSlide p.1.1 u (thetaParam p).2
theorem thetaHomParam_respects (u : unitInterval) {p q : SixIntervals} (h : GraphRel p q) :
    thetaHomParam u p=thetaHomParam u q := by
  rcases p with ⟨⟨i,s⟩,t⟩
  rcases q with ⟨⟨j,r⟩,v⟩
  rcases h with ⟨rfl,h|h⟩
  · rcases h with ⟨ht,hs⟩
    change t=0 at ht
    change s=r at hs
    subst t
    subst r
    cases s
    · have he (k : Fin 3) : (thetaParam ((k,false),0)).2=0 := by apply Subtype.ext; norm_num [thetaParam]
      change thetaSlide i u (thetaParam ((i,false),0)).2=thetaSlide j u (thetaParam ((j,false),0)).2
      rw [he,he,thetaSlide_zero,thetaSlide_zero]
    · have he (k : Fin 3) : (thetaParam ((k,true),0)).2=1 := by apply Subtype.ext; norm_num [thetaParam]
      change thetaSlide i u (thetaParam ((i,true),0)).2=thetaSlide j u (thetaParam ((j,true),0)).2
      rw [he,he,thetaSlide_one,thetaSlide_one]
  · rcases h with ⟨rfl,h|h⟩
    · cases h; rfl
    · have hh : t=1 := h
      subst t
      have he : (thetaParam ((i,s),1)).2=(thetaParam ((i,r),1)).2 := by
        cases s <;> cases r <;> apply Subtype.ext <;> norm_num [thetaParam]
      unfold thetaHomParam
      rw [he]
def thetaHom (p : unitInterval×SixEdgeGraph) : SixEdgeGraph :=
  Quotient.lift (thetaHomParam p.1) (fun a b h => thetaHomParam_respects p.1 h) p.2
theorem thetaHom_cont : Continuous thetaHom := by
  apply (isQuotientMap_quotient_mk' (s:=graphSetoid)).continuous_lift_prod_right
  change Continuous (fun p : unitInterval×SixIntervals => thetaHomParam p.1 p.2)
  -- swap the first two factors so that the finite edge-label is the discrete left factor
  let g : (Fin 3 × Bool) × (unitInterval × unitInterval) → SixEdgeGraph :=
    fun p => thetaHomParam p.2.1 (p.1,p.2.2)
  have hg : Continuous g := by
    apply continuous_prod_of_discrete_left.mpr
    intro p
    change Continuous (fun x : unitInterval×unitInterval => thetaSlide p.1 x.1 (thetaParam (p,x.2)).2)
    exact (thetaSlide_cont p.1).comp (continuous_fst.prodMk (continuous_snd.comp (thetaParam_cont.comp (continuous_const.prodMk continuous_snd))))
  exact hg.comp ((continuous_fst.comp continuous_snd).prodMk (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
theorem thetaHom_start (z : SixEdgeGraph) : thetaHom (0,z)=z := by
  refine Quotient.inductionOn z ?_
  intro p
  change thetaHomParam 0 p=_
  unfold thetaHomParam
  rw [thetaSlide_start]
  exact thetaPath_param p
theorem thetaHom_finish (z : SixEdgeGraph) :
    thetaHom (1,z)=expandPetals (collapseHorizontal z) := by
  refine Quotient.inductionOn z ?_
  intro p
  change thetaSlide p.1.1 1 (thetaParam p).2=petalPath (thetaParam p).1 (thetaParam p).2
  exact thetaSlide_finish _ _
def thetaSideHomotopy : ContinuousMap.Homotopy (ContinuousMap.id SixEdgeGraph)
    ((⟨expandPetals,expandPetals_cont⟩ : C(ActualBouquet,SixEdgeGraph)).comp
      (⟨collapseHorizontal,collapseHorizontal_cont⟩ : C(SixEdgeGraph,ActualBouquet))) where
  toFun := thetaHom
  continuous_toFun := thetaHom_cont
  map_zero_left := thetaHom_start
  map_one_left := thetaHom_finish
#print axioms thetaSlide_cont
#print axioms thetaPath_param
#print axioms thetaHom_cont
#print axioms thetaSideHomotopy
end ThomasYauProjection
end
