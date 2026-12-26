import InnerDiskRetract
open scoped Topology
noncomputable section
open Set Metric
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def scaledInner (c s r : ℝ) : Set (Scaled c s) := {p | ‖p.val.1‖≤r^2}

def scaledInnerHomeo (c s r : ℝ) : scaledInner c s r ≃ₜ innerPiece c s r where
  toFun p := ⟨p.val.val,p.property,p.val.property⟩
  invFun p := ⟨⟨p.val,p.property.2⟩,p.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem scale_x_norm (c s : ℝ) (p : Curve c) :
    ‖(scale c s p).val.1‖=s^2*‖p.val.1‖ := by
  change ‖(s:ℂ)^2*p.val.1‖=_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

def actualInnerDiskHomeo (c s r : ℝ) (hs : s≠0) :
    Over c (Metric.closedBall 0 (r^2/s^2)) ≃ₜ innerPiece c s r :=
  ((scaleActualHomeo c s hs).subtype (fun p : Curve c => by
    change p.val.1∈Metric.closedBall (0:ℂ) (r^2/s^2) ↔ ‖(scale c s p).val.1‖≤r^2
    rw [Metric.mem_closedBall,dist_zero_right,scale_x_norm,le_div_iff₀ (sq_pos_of_ne_zero hs)]
    rw [mul_comm])).trans (scaledInnerHomeo c s r)

def actualInnerBouquetEquiv (c s r : ℝ) (hc : c∈Ioc (0:ℝ) 1) (hs : s≠0)
    (hB : 2≤r^2/s^2) : ContinuousMap.HomotopyEquiv (innerPiece c s r) ActualBouquet :=
  (actualInnerDiskHomeo c s r hs).symm.toHomotopyEquiv.trans (diskBouquetEquiv c (r^2/s^2) hc hB)

theorem inner_small_homotopy (c s r : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (hsmall : s^2≤r^2/4) : Nonempty (ContinuousMap.HomotopyEquiv (innerPiece c s r) ActualBouquet) := by
  have hB : 2≤r^2/s^2 := by
    apply (le_div_iff₀ (sq_pos_of_ne_zero hs)).mpr
    nlinarith [sq_nonneg s]
  exact ⟨actualInnerBouquetEquiv c s r ⟨hc.1,hc.2.le⟩ hs hB⟩

#print axioms actualInnerDiskHomeo
#print axioms inner_small_homotopy
end ThomasYauInner
