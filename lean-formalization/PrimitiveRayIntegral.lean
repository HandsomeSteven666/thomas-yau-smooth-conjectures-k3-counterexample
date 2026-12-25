import PrimitiveRayDerivative
open scoped Topology
noncomputable section
open Set MeasureTheory
open ThomasYauProjection ThomasYauClosedPaths ThomasYauLocal
namespace ThomasYauPrimitive
theorem signedRayDensity_cont (c : ℝ) (i : Fin 3) (s : Bool) :
    Continuous (signedRayDensity c i s) := by
  cases s
  · exact rayDensity_cont c i
  · exact (rayDensity_cont c i).neg
theorem rayChart_cont_on_Icc {c : ℝ} (hc : 0<c) (C : PrimitiveChart c) (i : Fin 3) (s : Bool)
    (a b : unitInterval) (hC : rayPath c hc i s '' Icc a b⊆C.source) :
    ContinuousOn (rayChartFunction C i s) (Icc (a:ℝ) (b:ℝ)) := by
  let q : ℝ→Curve c := rayPath c hc i s ∘ projIcc 0 1 zero_le_one
  have hq : Continuous q := (rayPath c hc i s).continuous.comp continuous_projIcc
  have hqm : MapsTo q (Icc (a:ℝ) (b:ℝ)) C.source := by
    intro t ht
    have ht' : t∈Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1,ht.2.trans b.property.2⟩
    change rayPath c hc i s (projIcc 0 1 zero_le_one t)∈C.source
    rw [projIcc_of_mem zero_le_one ht']
    exact hC ⟨⟨t,ht'⟩,ht,rfl⟩
  apply ((chartValue_continuousOn C).comp hq.continuousOn hqm).congr
  intro t ht
  have ht' : t∈Icc (0:ℝ) 1 := ⟨a.property.1.trans ht.1,ht.2.trans b.property.2⟩
  change rayChartFunction C i s t=chartValue C (rayPath c hc i s (projIcc 0 1 zero_le_one t))
  rw [projIcc_of_mem zero_le_one ht']
  exact rayChart_eq hc C i s ⟨t,ht'⟩
theorem rayChart_increment {c : ℝ} (hc : 0<c) (C : PrimitiveChart c) (i : Fin 3) (s : Bool)
    (a b : unitInterval) (hab : a≤b) (hC : rayPath c hc i s '' Icc a b⊆C.source) :
    chartValue C (rayPath c hc i s b)-chartValue C (rayPath c hc i s a)=
      signedRayPrimitive c i s b-signedRayPrimitive c i s a := by
  have hi : IntervalIntegrable (signedRayDensity c i s) volume (a:ℝ) (b:ℝ) := (signedRayDensity_cont c i s).intervalIntegrable _ _
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (show (a:ℝ)≤(b:ℝ) from hab)
    (rayChart_cont_on_Icc hc C i s a b hC) (rayChart_deriv hc C i s a b hC) hi
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => signedRayPrimitive_deriv c i s t) hi
  rw [rayChart_eq hc C i s a,rayChart_eq hc C i s b] at h1
  exact h1.symm.trans h2
theorem ray_pathPotential {c : ℝ} (hc : 0<c) (i : Fin 3) (s : Bool) :
    IsPathPotential (rayPath c hc i s) (fun t=>signedRayPrimitive c i s t-signedRayPrimitive c i s 0) := by
  refine ⟨sub_self _,?_⟩
  intro C a b hab hC
  have h := rayChart_increment hc C i s a b hab hC
  change (signedRayPrimitive c i s b-signedRayPrimitive c i s 0)-(signedRayPrimitive c i s a-signedRayPrimitive c i s 0)=_
  linarith
theorem ray_pathIntegral_actual {c : ℝ} (hc : 0<c) (i : Fin 3) (s : Bool) :
    pathIntegral hc (rayPath c hc i s)=signedRayPrimitive c i s 1-signedRayPrimitive c i s 0 :=
  pathIntegral_eq hc _ _ (ray_pathPotential hc i s)
#print axioms rayChart_increment
#print axioms ray_pathPotential
#print axioms ray_pathIntegral_actual
end ThomasYauPrimitive
end
