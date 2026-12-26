import K3UniformFlowTaylor
import K3AllTimeFlowSymplectic
open scoped Topology ContDiff NNReal
open Set Filter Metric Topology Asymptotics
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem uniformTaylor_continuous_fderiv (F : P→P) (hF : Continuous F) (B : ℝ)
    (hB : ∀ x h, ‖F (x+h)-F x-fderiv ℝ F x h‖≤B*‖h‖^2) :
    Continuous (fderiv ℝ F) := by
  rw [continuous_clm_apply]
  intro v
  rw [continuous_iff_continuousAt]
  intro x
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ := ε/(4*(|B|+1)*(‖v‖^2+1))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδB : |B| *δ*‖v‖^2≤ε/4 := by
    dsimp [δ]
    have hden : 0<4*(|B|+1)*(‖v‖^2+1) := by positivity
    calc
      _ = (ε*(|B| *‖v‖^2))/(4*(|B|+1)*(‖v‖^2+1)) := by
        field_simp [hden.ne']; ring
      _ ≤ ε/4 := by
        apply (div_le_iff₀ hden).mpr
        have hC : |B| *‖v‖^2≤(|B|+1)*(‖v‖^2+1) := by
          exact mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (by positivity)
        calc
          _ ≤ ε*((|B|+1)*(‖v‖^2+1)) := mul_le_mul_of_nonneg_left hC hε.le
          _ = _ := by ring

  let A : P→P := fun y=>δ⁻¹ • (F (y+δ • v)-F y)
  have hA : Continuous A := continuous_const.smul ((hF.comp (continuous_id.add continuous_const)).sub hF)
  have happrox (y : P) : dist (A y) (fderiv ℝ F y v)≤ε/4 := by
    have he : A y-fderiv ℝ F y v=δ⁻¹ • (F (y+δ • v)-F y-fderiv ℝ F y (δ • v)) := by
      rw [map_smul,smul_sub,smul_smul,inv_mul_cancel₀ hδ.ne',one_smul]
    rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hδ.le)]
    have h := hB y (δ • v)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hδ] at h
    calc
      _ ≤ δ⁻¹*(B*(δ*‖v‖)^2) := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hδ.le)
      _ = B*δ*‖v‖^2 := by field_simp [hδ.ne']; ring
      _ ≤ |B| *δ*‖v‖^2 := by gcongr; exact le_abs_self B
      _ ≤ ε/4 := hδB
  obtain ⟨η,hη,hηA⟩ := Metric.continuousAt_iff.mp hA.continuousAt (ε/4) (by positivity)
  refine ⟨η,hη,?_⟩
  intro y hy
  calc
    dist (fderiv ℝ F y v) (fderiv ℝ F x v)
      ≤ dist (fderiv ℝ F y v) (A y)+dist (A y) (fderiv ℝ F x v) := dist_triangle _ _ _
    _ ≤ dist (fderiv ℝ F y v) (A y)+(dist (A y) (A x)+dist (A x) (fderiv ℝ F x v)) :=
      add_le_add_left (dist_triangle _ _ _) _
    _ < ε := by rw [dist_comm (fderiv ℝ F y v) (A y)]; linarith [happrox y,happrox x,hηA hy]

theorem actualFlow_contDiffOne_forward (V : ℝ × P→P) (hV : ContDiff ℝ ∞ V)
    (hk : HasCompactSupport V) (t s : ℝ) (hts : t≤s) :
    ContDiff ℝ 1 (fun x=>globalFieldFlow V hV hk t x s) := by
  let F : P→P := fun x=>globalFieldFlow V hV hk t x s
  have hF : Continuous F := (globalFieldFlowHomeo V hV hk t s).continuous
  have hD : Differentiable ℝ F := by
    intro x
    obtain ⟨U,hU,hDU⟩ := actualVariationalODE_exists V hV hk t s hts x
    exact (variational_is_initial_derivative V hV hk t s hts x U hU hDU).differentiableAt
  obtain ⟨B,hB⟩ := actualFlow_uniform_taylor V hV hk t s hts
  rw [show (1:WithTop ℕ∞)=0+1 from rfl,contDiff_succ_iff_fderiv]
  refine ⟨hD,by simp,?_⟩
  rw [contDiff_zero]
  exact uniformTaylor_continuous_fderiv F hF B hB

#print axioms actualFlow_contDiffOne_forward
end ThomasYauPrimitive
