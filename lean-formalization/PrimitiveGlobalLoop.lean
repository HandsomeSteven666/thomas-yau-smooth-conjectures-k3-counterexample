import PrimitiveTreeLift
open scoped Topology
noncomputable section
open Set MeasureTheory
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive
theorem graph_pathPotential (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (γ : C(unitInterval,SixEdgeGraph)) :
    IsPathPotential ((graphCurve c hc).comp γ) (fun t => graphPrimitive c hu hl (γ t)-graphPrimitive c hu hl (γ 0)) := by
  refine ⟨sub_self _,?_⟩
  intro C a b hab hC
  let w : Icc a b→graphOverlap c hc C := fun t => ⟨γ t.val,hC ⟨t.val,t.property,rfl⟩⟩
  have hw : Continuous w := (γ.continuous.comp continuous_subtype_val).subtype_mk _
  letI : PreconnectedSpace (Icc a b) := (isPreconnected_iff_preconnectedSpace.mp (unit_Icc_preconnected a b))
  have hloc := (graph_primitive_difference_locally_constant c hc C hu hl).comp_continuous hw
  have h := hloc.apply_eq_of_preconnectedSpace ⟨b,right_mem_Icc.mpr hab⟩ ⟨a,left_mem_Icc.mpr hab⟩
  change graphPrimitive c hu hl (γ b)-chartValue C (graphCurve c hc (γ b))=
      graphPrimitive c hu hl (γ a)-chartValue C (graphCurve c hc (γ a)) at h
  change (graphPrimitive c hu hl (γ b)-graphPrimitive c hu hl (γ 0))-
      (graphPrimitive c hu hl (γ a)-graphPrimitive c hu hl (γ 0))=
      chartValue C (graphCurve c hc (γ b))-chartValue C (graphCurve c hc (γ a))
  linarith
theorem graph_pathIntegral (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (γ : C(unitInterval,SixEdgeGraph)) :
    pathIntegral hc ((graphCurve c hc).comp γ)=graphPrimitive c hu hl (γ 1)-graphPrimitive c hu hl (γ 0) :=
  pathIntegral_eq hc _ _ (graph_pathPotential c hc hu hl γ)

theorem actual_curve_loop_integral_zero (c : ℝ) (hc : 0<c)
    (hu : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(verticalRoot c t*Complex.I).re)=0)
    (hl : (∫ x in -c..0,horizontalF c x)+(∫ t in (0:ℝ)..1,(lowerRoot c t*(-Complex.I)).re)=0)
    (γ : C(unitInterval,Curve c)) (hγ : γ 1=γ 0) :
    pathIntegral hc γ=0 := by
  let H : C(unitInterval×unitInterval,Curve c) :=
    (wholeCurve_to_tree c hc.le).toHomotopy.toContinuousMap.comp
      (⟨fun p => (p.1,γ p.2),continuous_fst.prodMk (γ.continuous.comp continuous_snd)⟩ : C(unitInterval×unitInterval,unitInterval×Curve c))
  let δ : C(unitInterval,SixEdgeGraph) :=
    (⟨(actualGraphHomeo c hc).symm,(actualGraphHomeo c hc).symm.continuous⟩ : C(Over c (Tree c),SixEdgeGraph)).comp
      ((globalTreeRetract c hc.le).comp γ)
  have h0 : squareRow H 0=γ := by
    apply ContinuousMap.ext
    intro t
    exact (wholeCurve_to_tree c hc.le).toHomotopy.map_zero_left (γ t)
  have h1 : squareRow H 1=(graphCurve c hc).comp δ := by
    apply ContinuousMap.ext
    intro t
    change (wholeCurve_to_tree c hc.le).toHomotopy (1,γ t)=_
    have hmap : (wholeCurve_to_tree c hc.le).toHomotopy (1,γ t)=globalTreeIncl c (globalTreeRetract c hc.le (γ t)) :=
      (wholeCurve_to_tree c hc.le).toHomotopy.map_one_left (γ t)
    rw [hmap]
    change globalTreeIncl c (globalTreeRetract c hc.le (γ t))=
      globalTreeIncl c (actualGraphHomeo c hc ((actualGraphHomeo c hc).symm (globalTreeRetract c hc.le (γ t))))
    rw [(actualGraphHomeo c hc).apply_symm_apply]
  have hside : squareCol H 1=squareCol H 0 := by
    apply ContinuousMap.ext
    intro t
    change (wholeCurve_to_tree c hc.le).toHomotopy (t,γ 1)=
      (wholeCurve_to_tree c hc.le).toHomotopy (t,γ 0)
    rw [hγ]
  have he := actual_square_boundary hc H
  rw [h0,h1,hside,sub_self,graph_pathIntegral c hc hu hl δ] at he
  have hδ : δ 1=δ 0 := by
    change (actualGraphHomeo c hc).symm (globalTreeRetract c hc.le (γ 1))=
      (actualGraphHomeo c hc).symm (globalTreeRetract c hc.le (γ 0))
    rw [hγ]
  rw [hδ,sub_self] at he
  linarith
#print axioms graph_pathIntegral
#print axioms actual_curve_loop_integral_zero
end ThomasYauPrimitive
end
