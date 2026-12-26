import K3ActualDarboux
import AnnulusLocalPatch
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauCompact ThomasYauPrimitive ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauCuspChart

theorem innerPiece_closed (c s r : ℝ) : IsClosed (innerPiece c s r) := by
  unfold innerPiece
  exact (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).inter
    (isClosed_eq (by fun_prop) (by fun_prop))

theorem innerPiece_bound (c s r R : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hr : 0<r) (hR : r≤R) (hs : s^2≤r^2/4) (p : P) (hp : p∈innerPiece c s r) :
    ‖p.1‖≤R^2 ∧ ‖p.2‖≤2*R^3 := by
  have hR0 := hr.le.trans hR
  have hR2 : r^2≤R^2 := by gcongr
  have hx := hp.1.trans hR2
  have hs2 : s^2≤R^2/4 := by linarith
  have hc0 : ‖(c:ℂ)‖≤1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc.1]; exact hc.2
  have h1 : ‖p.1+(c:ℂ)*(s:ℂ)^2‖≤(5/4)*R^2 := by
    calc
      _ ≤ ‖p.1‖+‖(c:ℂ)*(s:ℂ)^2‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_mul,norm_pow,show ‖(s:ℂ)‖=|s| by rw [Complex.norm_real,Real.norm_eq_abs],sq_abs]
        nlinarith [mul_le_mul_of_nonneg_right hc0 (sq_nonneg s)]
  have hx4 : ‖p.1‖^2≤R^4 := by
    nlinarith [norm_nonneg p.1,mul_nonneg (sub_nonneg.mpr hx) (norm_nonneg p.1)]
  have hs4 : s^4≤R^4/16 := by
    nlinarith [sq_nonneg s,mul_nonneg (sub_nonneg.mpr hs2) (sq_nonneg s)]
  have h2 : ‖p.1^2+(s:ℂ)^4‖≤(17/16)*R^4 := by
    calc
      _ ≤ ‖p.1^2‖+‖(s:ℂ)^4‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,show |s|^4=s^4 by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs,pow_mul]]
        linarith
  have hy := congrArg norm hp.2
  rw [norm_pow,norm_mul] at hy
  have hyB : ‖p.2‖^2≤4*R^6 := by
    rw [hy]
    calc
      _ ≤ ((5/4)*R^2)*((17/16)*R^4) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ _ := by nlinarith [show 0≤R^6 by positivity]
  refine ⟨hx,?_⟩
  exact le_of_sq_le_sq (by nlinarith [hyB]) (by positivity)

theorem innerPiece_compact (c s r R : ℝ) (hc : c∈Icc (0:ℝ) 1)
    (hr : 0<r) (hR : r≤R) (hs : s^2≤r^2/4) : IsCompact (innerPiece c s r) := by
  apply ((isCompact_closedBall (0:ℂ) (R^2)).prod (isCompact_closedBall (0:ℂ) (2*R^3))).of_isClosed_subset
    (innerPiece_closed c s r)
  intro p hp
  obtain ⟨h1,h2⟩ := innerPiece_bound c s r R hc hr hR hs p hp
  exact ⟨by simpa [Metric.mem_closedBall,dist_zero_right] using h1,by simpa [Metric.mem_closedBall,dist_zero_right] using h2⟩

theorem exists_patch_inside (V : Set P) (hV : IsOpen V) (h0 : (0:P)∈V) :
    ∃ R>0, R≤1 ∧ (Metric.closedBall (0:ℂ) (R^2) ×ˢ Metric.closedBall (0:ℂ) (2*R^3))⊆V := by
  obtain ⟨ε,hε,hsub⟩ := Metric.isOpen_iff.mp hV 0 h0
  let R := min 1 (ε/4)
  have hR : 0<R := lt_min one_pos (by positivity)
  have hR1 : R≤1 := min_le_left _ _
  have hRε : R≤ε/4 := min_le_right _ _
  refine ⟨R,hR,hR1,?_⟩
  intro p hp
  apply hsub
  rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
  have hx : ‖p.1‖≤R^2 := by simpa [Metric.mem_closedBall,dist_zero_right] using hp.1
  have hy : ‖p.2‖≤2*R^3 := by simpa [Metric.mem_closedBall,dist_zero_right] using hp.2
  have hR2 : R^2≤R := by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hR1)]
  have hR3 : R^3≤R := by nlinarith [mul_nonneg (sq_nonneg R) (sub_nonneg.mpr hR1)]
  exact ⟨by linarith,by linarith⟩

#print axioms innerPiece_bound
#print axioms innerPiece_compact
#print axioms exists_patch_inside
end ThomasYauCuspChart
