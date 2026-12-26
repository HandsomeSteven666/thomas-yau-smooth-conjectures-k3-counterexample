import K3ComplexDoubleSummable
noncomputable section
open scoped ContDiff Topology Manifold BigOperators
open Set Filter Function Topology Metric ThomasYauAtlas
namespace ThomasYauDeform

def bivariateSlot (m n : ℕ) (i : Fin (m+n)) : H →L[ℂ] ℂ :=
  if i.val < m then ContinuousLinearMap.fst ℂ ℂ ℂ else ContinuousLinearMap.snd ℂ ℂ ℂ

def bivariateMonomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (m n : ℕ) (c : F) : ContinuousMultilinearMap ℂ (fun _ : Fin (m+n) => H) F :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin (m+n)) c).compContinuousLinearMap (bivariateSlot m n)

theorem bivariate_monomial_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (m n : ℕ) (c : F) : ‖bivariateMonomial m n c‖ ≤ ‖c‖ := by
  unfold bivariateMonomial
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
  rw [ContinuousMultilinearMap.norm_mkPiRing]
  have h : (∏ i : Fin (m+n), ‖bivariateSlot m n i‖) ≤ 1 := by
    apply Finset.prod_le_one
    · intro i hi
      exact norm_nonneg _
    · intro i hi
      unfold bivariateSlot
      split
      · exact ContinuousLinearMap.norm_fst_le ℂ ℂ ℂ
      · exact ContinuousLinearMap.norm_snd_le ℂ ℂ ℂ
  simpa using mul_le_mul_of_nonneg_left h (norm_nonneg c)

theorem bivariate_monomial_diag {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (m n : ℕ) (c : F) (x : H) :
    bivariateMonomial m n c (fun _=>x)=(x.1^m*x.2^n) • c := by
  simp only [bivariateMonomial,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiRing_apply]
  congr 1
  rw [Fin.prod_univ_add]
  congr 1
  · have h (i : Fin m) : bivariateSlot m n (i.castAdd n) x = x.1 := by
      simp [bivariateSlot,i.isLt]
    simp_rw [h]
    simp
  · have h (i : Fin n) : bivariateSlot m n (i.natAdd m) x = x.2 := by
      have hn : ¬(m+i.val < m) := by omega
      simp [bivariateSlot,hn]
    simp_rw [h]
    simp

#print axioms bivariate_monomial_norm_le
#print axioms bivariate_monomial_diag
end ThomasYauDeform
