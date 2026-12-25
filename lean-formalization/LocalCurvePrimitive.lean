import LocalHolomorphicPrimitive
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
open scoped Topology
noncomputable section
open Set Metric
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive
def sqrtDomain (R : ℂ→ℂ) (a : ℂ) : Set ℂ := {x | 0<(R x/R a).re}
def sqrtBranch (R : ℂ→ℂ) (a : ℂ) : ℂ→ℂ := fun x => root (R a)*root (R x/R a)
theorem sqrtDomain_open {R : ℂ→ℂ} (h : Continuous R) (a : ℂ) :
    IsOpen (sqrtDomain R a) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (h.div_const _))
theorem sqrtDomain_mem {R : ℂ→ℂ} {a : ℂ} (ha : R a≠0) : a∈sqrtDomain R a := by
  change 0<(R a/R a).re
  simp [ha]
theorem sqrtBranch_sq {R : ℂ→ℂ} {a : ℂ} (ha : R a≠0) (x : ℂ) :
    sqrtBranch R a x ^2=R x := by
  unfold sqrtBranch
  rw [mul_pow,root_sq,root_sq,mul_div_cancel₀ _ ha]
theorem sqrtBranch_diff {R : ℂ→ℂ} (h : Differentiable ℂ R) (a : ℂ) :
    DifferentiableOn ℂ (sqrtBranch R a) (sqrtDomain R a) := by
  intro x hx
  have hslit : R x/R a∈Complex.slitPlane := Or.inl hx
  unfold sqrtBranch root
  exact ((differentiableAt_const _).mul (((h x).div_const _).cpow_const hslit)).differentiableWithinAt
theorem sqrtBranch_analytic {R : ℂ→ℂ} (h : Differentiable ℂ R) (a x : ℂ) (hx : x∈sqrtDomain R a) :
    AnalyticAt ℂ (sqrtBranch R a) x :=
  (sqrtBranch_diff h a).analyticAt ((sqrtDomain_open h.continuous a).mem_nhds hx)
theorem sqrtBranch_at {R : ℂ→ℂ} {a : ℂ} (ha : R a≠0) :
    sqrtBranch R a a = root (R a) := by
  unfold sqrtBranch
  simp [ha,root]
theorem actual_nonbranch_primitive (c : ℝ) (a y : ℂ) (ha : Q c a≠0) (hy : y^2=Q c a) :
    ∃ U : Set ℂ, IsOpen U ∧ a∈U ∧ ∃ g F : ℂ→ℂ, g a=y ∧
      (∀ x∈U, (g x)^2=Q c x ∧ HasDerivAt F (g x) x) := by
  let R := Q c
  have hR : Differentiable ℂ R := by unfold R Q; fun_prop
  let g : ℂ→ℂ := fun x => y*root (R x/R a)
  have hg : DifferentiableOn ℂ g (sqrtDomain R a) := by
    intro x hx
    have hslit : R x/R a∈Complex.slitPlane := Or.inl hx
    unfold g root
    exact ((differentiableAt_const _).mul (((hR x).div_const _).cpow_const hslit)).differentiableWithinAt
  have hga : g a=y := by simp [g,root,R,ha]
  have hana : AnalyticAt ℂ g a :=
    hg.analyticAt ((sqrtDomain_open hR.continuous a).mem_nhds (sqrtDomain_mem ha))
  obtain ⟨r,hr,F,hF⟩ := analytic_local_primitive hana
  refine ⟨Metric.ball a r,isOpen_ball,Metric.mem_ball_self hr,g,F,hga,?_⟩
  intro x hx
  refine ⟨?_,hF x hx⟩
  unfold g
  rw [mul_pow,hy,root_sq,mul_div_cancel₀ _ ha]
theorem actual_branch_factor (c : ℝ) (hc : 0<c) (a : ℂ) (ha : Q c a=0) :
    ∃ R : ℂ→ℂ, Differentiable ℂ R ∧ R a≠0 ∧ ∀ x, Q c x=(x-a)*R x := by
  rcases (Q_zero_iff c a).mp ha with rfl|rfl|rfl
  · refine ⟨fun x => x^2+1,by fun_prop,?_,?_⟩
    · intro h
      have hh := congrArg Complex.re h
      simp [pow_two,Complex.mul_re] at hh
      nlinarith [sq_nonneg c]
    · intro x; simp [Q]
  · refine ⟨fun x => (x+(c:ℂ))*(x+Complex.I),by fun_prop,?_,?_⟩
    · simp only [mul_ne_zero_iff]
      constructor
      · intro h
        have hh := congrArg Complex.im h
        simp at hh
      · intro h
        have hh := congrArg Complex.im h
        simp at hh
    · intro x; rw [Q_factor]; ring
  · refine ⟨fun x => (x+(c:ℂ))*(x-Complex.I),by fun_prop,?_,?_⟩
    · simp only [mul_ne_zero_iff]
      constructor
      · intro h
        have hh := congrArg Complex.im h
        simp at hh
      · intro h
        have hh := congrArg Complex.im h
        norm_num at hh
    · intro x; rw [Q_factor]; ring
theorem actual_branch_primitive (c : ℝ) (hc : 0<c) (a : ℂ) (ha : Q c a=0) :
    ∃ U : Set ℂ, IsOpen U ∧ (0:ℂ)∈U ∧ ∃ g F : ℂ→ℂ,
      g a≠0 ∧
      ∀ w∈U, (w*g (a+w^2))^2=Q c (a+w^2) ∧
        HasDerivAt (fun v : ℂ => a+v^2) (2*w) w ∧
        HasDerivAt F ((w*g (a+w^2))*(2*w)) w := by
  obtain ⟨R,hR,hn,he⟩ := actual_branch_factor c hc a ha
  let g := sqrtBranch R a
  have hga : g a≠0 := by
    intro h
    have hs := sqrtBranch_sq hn a
    change (g a)^2=R a at hs
    rw [h,zero_pow (by norm_num)] at hs
    exact hn hs.symm
  let A : Set ℂ := (fun w : ℂ => a+w^2) ⁻¹' sqrtDomain R a
  have hA : IsOpen A := (sqrtDomain_open hR.continuous a).preimage (by fun_prop)
  have hA0 : (0:ℂ)∈A := by
    change a+(0:ℂ)^2∈sqrtDomain R a
    simpa using sqrtDomain_mem hn
  let k : ℂ→ℂ := fun w => (w*g (a+w^2))*(2*w)
  have hk : DifferentiableOn ℂ k A := by
    intro w hw
    have hd := sqrtBranch_diff hR a (a+w^2) hw
    have hdiff : DifferentiableAt ℂ g (a+w^2) :=
      hd.differentiableAt ((sqrtDomain_open hR.continuous a).mem_nhds hw)
    unfold k
    have hp : DifferentiableAt ℂ (fun w : ℂ=>a+w^2) w := by fun_prop
    have hg' := hdiff.comp w hp
    exact ((differentiableAt_id.mul hg').mul (by fun_prop)).differentiableWithinAt
  obtain ⟨r,hr,F,hF⟩ := analytic_local_primitive (hk.analyticAt (hA.mem_nhds hA0))
  refine ⟨Metric.ball 0 r,isOpen_ball,Metric.mem_ball_self hr,g,F,hga,?_⟩
  intro w hw
  refine ⟨?_,?_,hF w hw⟩
  · unfold g
    rw [mul_pow,sqrtBranch_sq hn,he]
    ring
  · convert (hasDerivAt_const w a).add ((hasDerivAt_id w).pow 2) using 1 <;> simp
#print axioms actual_nonbranch_primitive
#print axioms actual_branch_factor
#print axioms actual_branch_primitive
end ThomasYauPrimitive
end
