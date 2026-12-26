import K3ActualCoreVelocity
import K3JointAnnularEmbedding
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def annulusTangent (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (w v : ℂ) : P := (2*w*v,fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w v)

def annulusVelocity (c s R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (w : ℂ) : P := (0,cutoffTimeD c s R a b hc hs G w)

theorem annulusTangent_lagrangian (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) (u v : ℂ) :
    (wedge (annulusTangent c s r R a b hc hs G w u) (annulusTangent c s r R a b hc hs G w v)).re=0 := by
  have h := normalizedCutoff_lagrangian c s r R a b hc hs hG w hw u v
  have he : wedge (annulusTangent c s r R a b hc hs G w u) (annulusTangent c s r R a b hc hs G w v)=
     -((fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w u)*(2*w)*v-
       (fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w v)*(2*w)*u) := by
    simp [wedge,annulusTangent]; ring
  rw [he,Complex.neg_re,h,neg_zero]

theorem annulusTangent_normal_eq (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (w : ℂ) (hw : w∈annulusGood c s) (X : P)
    (hX : ∀ v : ℂ, (wedge X (annulusTangent c s r R a b hc hs G w v)).re=0) :
    ∃ u : ℂ, X=annulusTangent c s r R a b hc hs G w u := by
  let u : ℂ := X.1/(2*w)
  let Y : P := X-annulusTangent c s r R a b hc hs G w u
  have hn : 2*w≠0 := mul_ne_zero (by norm_num) hw.1
  have hY1 : Y.1=0 := by
    change X.1-2*w*(X.1/(2*w))=0
    field_simp [hn]
  have hY (v : ℂ) : (wedge Y (annulusTangent c s r R a b hc hs G w v)).re=0 := by
    have he : wedge Y (annulusTangent c s r R a b hc hs G w v)=
        wedge X (annulusTangent c s r R a b hc hs G w v)-
        wedge (annulusTangent c s r R a b hc hs G w u) (annulusTangent c s r R a b hc hs G w v) := by
      simp [Y,wedge,Prod.fst_sub,Prod.snd_sub]; ring
    rw [he,Complex.sub_re,hX,annulusTangent_lagrangian c s r R a b hc hs hG w hw u v,sub_self]
  have hY2 : Y.2=0 := by
    have h1 := hY (1/(2*w))
    have h2 := hY (Complex.I/(2*w))
    have hX1 : 2*w*(1/(2*w))=1 := by field_simp [hn]
    have hX2 : 2*w*(Complex.I/(2*w))=Complex.I := by field_simp [hn]
    have hRe : Y.2.re=0 := by
      change (Y.1*(fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w (1/(2*w)))-(2*w*(1/(2*w)))*Y.2).re=0 at h1
      rw [hY1,hX1] at h1
      simpa using h1
    have hIm : Y.2.im=0 := by
      change (Y.1*(fderiv ℝ (normalizedCutoff c s r R a b hc hs G) w (Complex.I/(2*w)))-(2*w*(Complex.I/(2*w)))*Y.2).re=0 at h2
      rw [hY1,hX2] at h2
      simpa [Complex.mul_re] using h2
    exact Complex.ext hRe hIm
  exact ⟨u,sub_eq_zero.mp (show Y=0 from Prod.ext hY1 hY2)⟩

theorem actual_annular_normal_velocity (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H)
    (hpres : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (s : ℝ) (hs : s∈Icc l u) (w : ℂ) (hw : r<‖w‖ ∧ ‖w‖<R) :
    ∃ v : ℂ, spatialHamiltonianField H (s,normalizedGraph c s r R a b hc (hl.trans_le hs.1).ne' G w)-
      annulusVelocity c s R a b hc (hl.trans_le hs.1).ne' G w=
      annulusTangent c s r R a b hc (hl.trans_le hs.1).ne' G w v := by
  let hs0 : s≠0 := (hl.trans_le hs.1).ne'
  have hw' : w∈fixedAnnulus r R := ⟨hw.1.le,hw.2.le⟩
  have hg := hsub s hs hw'
  let p := normalizedGraph c s r R a b hc hs0 G w
  let F : P→ℝ := fun q=>H (s,q)
  have hin : ContDiff ℝ ∞ (fun q : P=>(s,q)) := contDiff_const.prodMk contDiff_id
  have hD : DifferentiableAt ℝ F p := (hH.comp hin).differentiable (by simp) p
  have hy := ((normalizedCutoff_smooth c s r R a b hc hs0 hG w hg).contDiffAt
    ((annulusGood_open c s).mem_nhds hg)).differentiableAt (by simp)
  have hx := ((hasDerivAt_id w).pow 2).complexToReal_fderiv
  have ht := hx.prodMk hy.hasFDerivAt
  have hcomp := hD.hasFDerivAt.comp w ht
  have hnear : ∀ᶠ z in 𝓝 w, z∈fixedAnnulus r R := by
    have hO : IsOpen {z : ℂ | r<‖z‖ ∧ ‖z‖<R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    exact Filter.mem_of_superset (hO.mem_nhds hw) (fun z hz=>⟨hz.1.le,hz.2.le⟩)
  have he : (F ∘ normalizedGraph c s r R a b hc hs0 G) =ᶠ[𝓝 w]
      fun z=> -cutoffFluxPotential c s R a b hc hs0 G z := by
    filter_upwards [hnear] with z hz
    have hmem : (s,z)∈Icc l u ×ˢ fixedAnnulus r R := ⟨hs,hz⟩
    have heq := jointNormalizedGraph_value c r R a b hc G s hs0 z
    have h := hpres _ (Or.inr ⟨(s,z),hmem,rfl⟩)
    rw [replacementPrescription_annulus c r R a b l u hc hG hl hra hab hsub hInj ⟨(s,z),hmem⟩,heq] at h
    change H (s,normalizedGraph c s r R a b hc hs0 G z)=-jointFlux c R a b hc G (s,z) at h
    rw [jointFlux,dif_pos hs0] at h
    exact h
  have hN := (cutoffFluxPotential_deriv c s R a b hc hs0 hG w hg).neg
  have hE := (hcomp.congr_of_eventuallyEq he.symm).fderiv.symm.trans hN.fderiv
  have hTan (v : ℂ) : fderiv ℝ F p (annulusTangent c s r R a b hc hs0 G w v)=
      -fderiv ℝ (cutoffFluxPotential c s R a b hc hs0 G) w v := by
    have hv := congrArg (fun L : ℂ→L[ℝ]ℝ=>L v) hE
    rw [(cutoffFluxPotential_deriv c s R a b hc hs0 hG w hg).fderiv]
    simpa [annulusTangent,one_mul,Complex.reCLM_apply] using hv
  let X := spatialHamiltonianField H (s,p)
  let U := annulusVelocity c s R a b hc hs0 G w
  apply annulusTangent_normal_eq c s r R a b hc hs0 hG w hg (X-U)
  intro v
  have hX := spatialHamiltonianField_contract H (s,p) (annulusTangent c s r R a b hc hs0 G w v)
  change (wedge X _).re=_ at hX
  rw [←spatial_fderiv_slice H hH s p,hTan,neg_neg,(cutoffFluxPotential_deriv c s R a b hc hs0 hG w hg).fderiv] at hX
  have hW : wedge (X-U) (annulusTangent c s r R a b hc hs0 G w v)=
      wedge X (annulusTangent c s r R a b hc hs0 G w v)-wedge U (annulusTangent c s r R a b hc hs0 G w v) := by
    simp [wedge,Prod.fst_sub,Prod.snd_sub]; ring
  rw [hW,Complex.sub_re,hX]
  simp [annulusVelocity,U,wedge,annulusTangent]
  ring

#print axioms actual_annular_normal_velocity
end ThomasYauPrimitive
