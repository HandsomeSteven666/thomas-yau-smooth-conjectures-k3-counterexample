import K3WeightedSeries
open scoped Topology
noncomputable section
open Set Metric Filter
namespace ThomasYauCuspChart

def cuspDefect (p : ℂ × ℂ) := p.2^2-p.1^3
def scalarResidue (k z : ℂ) := -k/(12*((1+z)^((12:ℂ)⁻¹))^11)
theorem scalarResidue_eq (k : ℂ) (p : ℂ × ℂ) :
    scalarResidue k (cuspDefect p)=residueCoeff k p := by
  unfold scalarResidue cuspDefect residueCoeff cuspT
  rw [add_sub_assoc]
theorem scalarResidue_zero (k : ℂ) : scalarResidue k 0= -k/12 := by
  simp [scalarResidue,Complex.one_cpow]
theorem scalarResidue_analytic (k : ℂ) : AnalyticAt ℂ (scalarResidue k) 0 := by
  have h : DifferentiableOn ℂ (scalarResidue k) {z : ℂ | 0<(1+z).re} := by
    intro z hz
    have hp : 0<(1+z).re := hz
    have hn : 1+z≠0 := by
      intro h; rw [h,Complex.zero_re] at hp; exact lt_irrefl _ hp
    have hd : DifferentiableAt ℂ (fun z : ℂ => (1+z)^((12:ℂ)⁻¹)) z :=
      (differentiableAt_id.const_add 1).cpow_const (Or.inl hp)
    have hden : (12:ℂ)*((1+z)^((12:ℂ)⁻¹))^11≠0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero _ (Complex.cpow_ne_zero_iff.mpr (Or.inl hn)))
    have hd' : DifferentiableAt ℂ (fun z : ℂ => 12*((1+z)^((12:ℂ)⁻¹))^11) z :=
      (hd.pow 11).const_mul 12
    exact ((differentiableAt_const _).div hd' hden).differentiableWithinAt
  have hopen : IsOpen {z : ℂ | 0<(1+z).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add continuous_id))
  exact (h.analyticOnNhd hopen) 0 (by norm_num)

def localFifthRoot (g : ℂ→ℂ) (z : ℂ) : ℂ :=
  (g 0)^((5:ℂ)⁻¹)*(g z/g 0)^((5:ℂ)⁻¹)
theorem fifthRoot_pow (g : ℂ→ℂ) (h0 : g 0≠0) (z : ℂ) :
    localFifthRoot g z ^ 5=g z := by
  unfold localFifthRoot
  rw [mul_pow,Complex.cpow_ofNat_inv_pow,Complex.cpow_ofNat_inv_pow,mul_comm,div_mul_cancel₀ _ h0]

theorem actual_weighted_fifth_root (k : ℂ) (hk : k≠0) :
    ∃ (r : ℝ) (g q : ℂ→ℂ), 0<r ∧ g 0= -k/12 ∧
      ∀ z∈Metric.ball 0 r, q z≠0 ∧ DifferentiableAt ℂ q z ∧
        q z^5+6*z*q z^4*deriv q z=scalarResidue k z := by
  obtain ⟨r,g,hr,hg0,hg⟩ := local_weighted_solution (scalarResidue k) (scalarResidue_analytic k)
  have h0 : g 0≠0 := by rw [hg0,scalarResidue_zero]; exact div_ne_zero (neg_ne_zero.mpr hk) (by norm_num)
  have hdiff := (hg 0 (Metric.mem_ball_self hr)).1
  have ht : ∀ᶠ z in 𝓝 (0:ℂ), 0<(g z/g 0).re := by
    have hd := Complex.continuous_re.continuousAt.comp
      (hdiff.continuousAt.div_const (g 0))
    have he : 0<(g 0/g 0).re := by rw [div_self h0,Complex.one_re]; norm_num
    exact hd.tendsto (Ioi_mem_nhds he)
  obtain ⟨ρ,hρ,hsub⟩ := Metric.mem_nhds_iff.mp ht
  let r' := min r ρ
  have hr' : 0<r' := lt_min hr hρ
  refine ⟨r',g,localFifthRoot g,hr',hg0.trans (scalarResidue_zero k),?_⟩
  intro z hz
  have hz1 : z∈Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _) hz
  have hz2 : z∈Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_right _ _) hz
  have hpos : 0<(g z/g 0).re := hsub hz2
  have hdq : DifferentiableAt ℂ (localFifthRoot g) z := by
    unfold localFifthRoot
    exact ((((hg z hz1).1.div_const (g 0)).cpow_const (Or.inl hpos))).const_mul _
  have hgz : g z≠0 := by
    intro h; rw [h,zero_div,Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have hqz : localFifthRoot g z≠0 := by
    intro h
    have hp := fifthRoot_pow g h0 z
    rw [h,zero_pow (by norm_num : 5≠0)] at hp
    exact hgz hp.symm
  have hder := hdq.hasDerivAt.pow 5
  have he : (fun z => localFifthRoot g z^5) = g := funext (fifthRoot_pow g h0)
  have hder' : HasDerivAt g (5*localFifthRoot g z^4*deriv (localFifthRoot g) z) z := by
    simpa [he,mul_assoc] using hder
  have hform := (hg z hz1).2
  rw [hder'.deriv,← fifthRoot_pow g h0 z] at hform
  refine ⟨hqz,hdq,?_⟩
  convert hform using 1
  ring
#print axioms scalarResidue_analytic
#print axioms actual_weighted_fifth_root
end ThomasYauCuspChart
