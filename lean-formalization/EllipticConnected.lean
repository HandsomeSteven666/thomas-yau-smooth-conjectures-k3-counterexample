import CompactRegularCover
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

theorem bouquet_pathConnected : PathConnectedSpace ActualBouquet := by
  haveI : PathConnectedSpace unitInterval := isPathConnected_iff_pathConnectedSpace.mp ((convex_Icc (0:ℝ) 1).isPathConnected ⟨0,by norm_num [unitInterval]⟩)
  have hj (p : ActualBouquet) : Joined petalOrigin p := by
    refine Quotient.inductionOn p ?_
    intro z
    let f : unitInterval→ActualBouquet := fun t => petalMk (z.1,t)
    have hf : Continuous f := continuous_quot_mk.comp (continuous_const.prodMk continuous_id)
    have h0 : f 0=petalOrigin := (petalMk_eq_center _).mpr (Or.inr (Or.inl rfl))
    exact ⟨((PathConnectedSpace.somePath (0:unitInterval) z.2).map hf).cast h0.symm rfl⟩
  exact ⟨⟨petalOrigin⟩,fun p q => (hj p).symm.trans (hj q)⟩

theorem pathConnected_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace Y] (e : ContinuousMap.HomotopyEquiv X Y) : PathConnectedSpace X := by
  have hpath (x : X) : Joined (e.invFun (e.toFun x)) x := by
    obtain ⟨H⟩ := e.left_inv
    exact ⟨⟨⟨fun t => H (t,x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.map_zero_left x,H.map_one_left x⟩⟩
  exact ⟨⟨e.invFun (Classical.choice (inferInstance : Nonempty Y))⟩,fun p q =>
    (Joined.trans (hpath p).symm (Joined.trans (⟨(PathConnectedSpace.somePath (e.toFun p) (e.toFun q)).map e.invFun.continuous⟩ : Joined _ _) (hpath q)))⟩

theorem scaledCurve_pathConnected (c s : ℝ) (hc : 0<c) (hs : s≠0) : PathConnectedSpace (Scaled c s) := by
  haveI : PathConnectedSpace ActualBouquet := bouquet_pathConnected
  exact pathConnected_of_homotopyEquiv ((scaleActualHomeo c s hs).symm.toHomotopyEquiv.trans (actualCurveBouquetEquiv c hc))

theorem compactElliptic_pathConnected (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    PathConnectedSpace (OnePoint (Scaled c s)) := by
  haveI : PathConnectedSpace (Scaled c s) := scaledCurve_pathConnected c s hc.1 hs
  let R := 2*|s|+1
  have hR : 0<R := by dsimp [R]; positivity
  have hss : s^2≤R^2/4 := by dsimp [R]; nlinarith [sq_abs s,abs_nonneg s]
  let z0 : capDisk 1 R := ⟨0,by simp [capDisk,hR.le]⟩
  let z1 : capDisk 1 R := ⟨(1/R:ℝ),by
    change (↑(1/R):ℂ)∈Metric.closedBall (0:ℂ) (‖(1:ℂ)‖/R)
    rw [Metric.mem_closedBall,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (div_nonneg one_pos.le hR.le),norm_one]⟩
  let g := ellipticDiskMap c s R hc.1 hR 1 one_ne_zero
  have hg := ellipticDiskMap_cont c s R hc hR hss 1 one_ne_zero
  have hz1 : z1.val≠0 := by
    change (↑(1/R):ℂ)≠0
    exact_mod_cast (div_ne_zero one_ne_zero hR.ne')
  let p1 : Scaled c s := (outerParam c s R hc.1 hR ⟨1/z1.val,capDisk_inv_outer _ one_ne_zero R hR z1 hz1⟩).val
  have hp1 : g z1=(p1 : OnePoint (Scaled c s)) := ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz1
  haveI : PathConnectedSpace (capDisk 1 R) := isPathConnected_iff_pathConnectedSpace.mp
    ((convex_closedBall (0:ℂ) (‖(1:ℂ)‖/R)).isPathConnected ⟨0,z0.property⟩)
  have h0 : Joined (OnePoint.infty : OnePoint (Scaled c s)) (p1 : OnePoint (Scaled c s)) := by
    exact ⟨((PathConnectedSpace.somePath z0 z1).map hg).cast (by simp [g,z0,ellipticDiskMap]) hp1.symm⟩
  have hj (p : OnePoint (Scaled c s)) : Joined OnePoint.infty p := by
    induction p using OnePoint.rec with
    | infty => exact Joined.refl _
    | coe p => exact h0.trans ⟨(PathConnectedSpace.somePath p1 p).map OnePoint.continuous_coe⟩
  exact ⟨⟨OnePoint.infty⟩,fun p q => (hj p).symm.trans (hj q)⟩

#print axioms compactElliptic_pathConnected
end ThomasYauInner
