import K3AnnulusJointSmooth
open scoped Topology
open Set Filter Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def localAnnulusRootDomain (w₀ : ℂ) : Set ℂ := {x | 0<(x/w₀^2).re}
def localAnnulusRoot (w₀ x : ℂ) : ℂ := w₀*root (x/w₀^2)

theorem localAnnulusRootDomain_open (w₀ : ℂ) : IsOpen (localAnnulusRootDomain w₀) :=
  isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.div_const _))

theorem localAnnulusRoot_center (w₀ : ℂ) (hw₀ : w₀≠0) :
    w₀^2∈localAnnulusRootDomain w₀ ∧ localAnnulusRoot w₀ (w₀^2)=w₀ := by
  have hn : w₀^2≠0 := pow_ne_zero 2 hw₀
  constructor
  · change 0<(w₀^2/w₀^2).re
    simp [hn]
  · simp [localAnnulusRoot,root,hn,Complex.one_cpow]

theorem localAnnulusRoot_sq (w₀ x : ℂ) (hw₀ : w₀≠0) :
    localAnnulusRoot w₀ x^2=x := by
  unfold localAnnulusRoot
  rw [mul_pow,root_sq,mul_div_cancel₀ _ (pow_ne_zero 2 hw₀)]

theorem localAnnulusRoot_ne (w₀ x : ℂ) (hw₀ : w₀≠0) (hx : x∈localAnnulusRootDomain w₀) :
    localAnnulusRoot w₀ x≠0 := by
  intro h
  have he := localAnnulusRoot_sq w₀ x hw₀
  rw [h,zero_pow (by decide : (2:ℕ)≠0)] at he
  change 0<(x/w₀^2).re at hx
  rw [←he,zero_div,Complex.zero_re] at hx
  exact lt_irrefl _ hx

theorem localAnnulusRoot_hasDeriv (w₀ x : ℂ) (hw₀ : w₀≠0) (hx : x∈localAnnulusRootDomain w₀) :
    HasDerivAt (localAnnulusRoot w₀) (1/(2*localAnnulusRoot w₀ x)) x := by
  have hD : DifferentiableAt ℂ (localAnnulusRoot w₀) x := by
    unfold localAnnulusRoot root
    exact (differentiableAt_const _).mul ((differentiableAt_id.div_const _).cpow_const (Or.inl hx))
  have he : (fun z=>localAnnulusRoot w₀ z^2) =ᶠ[𝓝 x] id :=
    Eventually.of_forall (localAnnulusRoot_sq w₀ · hw₀)
  have h := (hD.hasDerivAt.pow 2).congr_of_eventuallyEq he.symm
  have hEq := h.deriv.symm.trans (hasDerivAt_id x).deriv
  simp only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one] at hEq
  convert hD.hasDerivAt using 1
  exact (div_eq_iff (mul_ne_zero (by norm_num) (localAnnulusRoot_ne w₀ x hw₀ hx))).mpr (by
    linear_combination -hEq)

def localAnnulusHamiltonian (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    (G : Curve c→ℝ) (w₀ : ℂ) (p : P) : ℝ :=
  -cutoffFluxPotential c s R a b hc hs G (localAnnulusRoot w₀ p.1)

theorem localAnnulusHamiltonian_deriv (c s R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w₀ : ℂ) (hw₀ : w₀≠0) (p : P)
    (hp : p.1∈localAnnulusRootDomain w₀) (hgood : localAnnulusRoot w₀ p.1∈annulusGood c s) (v : P) :
    fderiv ℝ (localAnnulusHamiltonian c s R a b hc hs G w₀) p v =
      (cutoffTimeD c s R a b hc hs G (localAnnulusRoot w₀ p.1)*v.1).re := by
  let w := localAnnulusRoot w₀ p.1
  have hd := ((cutoffFluxPotential_deriv c s R a b hc hs hG w hgood).comp p.1
    (localAnnulusRoot_hasDeriv w₀ p.1 hw₀ hp).complexToReal_fderiv).comp p
    (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt
  have h := hd.neg
  rw [show fderiv ℝ (localAnnulusHamiltonian c s R a b hc hs G w₀) p=_ from h.fderiv]
  change -((-cutoffTimeD c s R a b hc hs G w*(2*w))*((1/(2*w))*v.1)).re=_
  rw [←Complex.neg_re]
  congr 1
  have hn : 2*w≠0 := mul_ne_zero (by norm_num) hgood.1
  field_simp [hn,hgood.1]; ring

-- Explicit local translation in the fiber coordinate; the first coordinate
-- is fixed. No abstract ODE solution is assumed.
def localAnnulusFlow (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ) (w₀ : ℂ) (s₀ s : ℝ) (p : P) : P :=
  (p.1,p.2+cutoffTimeY c r R a b hc G (localAnnulusRoot w₀ p.1) s-
    cutoffTimeY c r R a b hc G (localAnnulusRoot w₀ p.1) s₀)

theorem localAnnulusFlow_identity (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ) (w₀ : ℂ) (s : ℝ) (p : P) :
    localAnnulusFlow c r R a b hc G w₀ s s p=p := by
  apply Prod.ext <;> simp [localAnnulusFlow]

theorem localAnnulusFlow_comp (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ) (w₀ : ℂ)
    (s₀ s₁ s₂ : ℝ) (p : P) :
    localAnnulusFlow c r R a b hc G w₀ s₁ s₂ (localAnnulusFlow c r R a b hc G w₀ s₀ s₁ p)=
      localAnnulusFlow c r R a b hc G w₀ s₀ s₂ p := by
  apply Prod.ext
  · rfl
  · simp [localAnnulusFlow]
    ring

theorem localAnnulusFlow_actual_Hamiltonian (c s r R a b s₀ : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w₀ : ℂ) (hw₀ : w₀≠0) (p : P)
    (hp : p.1∈localAnnulusRootDomain w₀) (hR : (R:ℂ)∈annulusGood c s)
    (hgood : localAnnulusRoot w₀ p.1∈annulusGood c s) :
    let V := (0,cutoffTimeD c s R a b hc hs G (localAnnulusRoot w₀ p.1))
    HasDerivAt (fun t : ℝ=>localAnnulusFlow c r R a b hc G w₀ s₀ t p) V s ∧
      ∀ v : P, (wedge V v).re =
        -fderiv ℝ (localAnnulusHamiltonian c s R a b hc hs G w₀)
          (localAnnulusFlow c r R a b hc G w₀ s₀ s p) v := by
  dsimp only
  constructor
  · exact (hasDerivAt_const s p.1).prodMk
      (((cutoffTimeY_deriv c s r R a b hc hs hG _ hR hgood).const_add p.2).sub_const _)
  · intro v
    rw [localAnnulusHamiltonian_deriv c s R a b hc hs hG w₀ hw₀ (localAnnulusFlow c r R a b hc G w₀ s₀ s p) hp hgood v]
    simp [wedge,localAnnulusFlow]
    ring

theorem localAnnulusFlow_moves_graph (c s₀ s₁ r R a b : ℝ) (hc : 0<c)
    (hs₀ : s₀≠0) (hs₁ : s₁≠0) (G : Curve c→ℝ) (w : ℂ) (hw : w≠0) :
    localAnnulusFlow c r R a b hc G w s₀ s₁ (normalizedGraph c s₀ r R a b hc hs₀ G w)=
      normalizedGraph c s₁ r R a b hc hs₁ G w := by
  unfold localAnnulusFlow normalizedGraph
  rw [(localAnnulusRoot_center w hw).2,cutoffTimeY,dif_pos hs₁,cutoffTimeY,dif_pos hs₀]
  apply Prod.ext
  · rfl
  · simp

#print axioms localAnnulusFlow_actual_Hamiltonian
#print axioms localAnnulusFlow_moves_graph
end ThomasYauPrimitive
