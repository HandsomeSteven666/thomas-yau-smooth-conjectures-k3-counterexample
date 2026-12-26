import K3GlobalDarbouxField
import K3ActualCompactHamiltonian
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def exteriorCutoff (b B : ℝ) (p : ℝ × P) : ℝ :=
  radialChi (b^2) (B^2) p.2.1

theorem exteriorCutoff_smooth (b B : ℝ) : ContDiff ℝ ∞ (exteriorCutoff b B) :=
  (radialChi_smooth _ _).comp (contDiff_fst.comp contDiff_snd)

theorem exteriorCutoff_one (b B : ℝ) (hb : 0≤b) (hbB : b<B)
    (p : ℝ × P) (hp : ‖p.2.1‖≤b) :
    exteriorCutoff b B p=1 := by
  unfold exteriorCutoff radialChi
  apply Real.smoothTransition.one_of_one_le
  have hsq : b^2<B^2 := by nlinarith
  apply (le_div_iff₀ (sub_pos.mpr hsq)).mpr
  rw [←Complex.sq_norm]
  nlinarith [norm_nonneg p.2.1]

theorem exteriorCutoff_zero (b B : ℝ) (hb : 0≤b) (hbB : b<B)
    (p : ℝ × P) (hp : B≤‖p.2.1‖) :
    exteriorCutoff b B p=0 := by
  unfold exteriorCutoff radialChi
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : b^2<B^2 := by nlinarith
  apply div_nonpos_of_nonpos_of_nonneg _ (sub_nonneg.mpr hsq.le)
  rw [←Complex.sq_norm]
  nlinarith

theorem exteriorPrescription_zero (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (p : ℝ × P) (hp : p∈jointReplacement c r R a b l u hc G) (hb : b<‖p.2.1‖) :
    replacementPrescription c r R a b l u hc G p=0 := by
  have hAnn : p∈jointAnnularPiece c r R a b l u hc G :=
    hp.resolve_left (fun hi=>not_le_of_gt (hra.trans (hab.trans hb)) hi.2.1)
  obtain ⟨z,hz,rfl⟩ := hAnn
  have hs : z.1≠0 := (hl.trans_le hz.1.1).ne'
  have hb' : b<Complex.normSq z.2 := by rw [normSq_square_norm]; exact hb
  rw [replacementPrescription_annulus c r R a b l u hc hG hl hra hab hsub hInj ⟨z,hz⟩]
  change -jointFlux c R a b hc G z = 0
  rw [jointFlux,dif_pos hs,cutoffFluxPotential]
  have hχ := (radialChi_outer a b hab z.2 hb').self_of_nhds
  simp [hχ]

def stationaryHamiltonian (H : ℝ × P→ℝ) (b B : ℝ) (p : ℝ × P) : ℝ :=
  exteriorCutoff b B p*H p

theorem stationaryHamiltonian_preserves (c r R a b l u : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (hl : 0<l) (hra : r^2<a) (hab : a<b)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hInj : InjOn (jointNormalizedGraph c r R a b hc G) (Icc l u ×ˢ fixedAnnulus r R))
    (H : ℝ × P→ℝ) (hH : ∀ p∈jointReplacement c r R a b l u hc G,
      H p=replacementPrescription c r R a b l u hc G p)
    (B : ℝ) (hbB : b<B) (p : ℝ × P) (hp : p∈jointReplacement c r R a b l u hc G) :
    stationaryHamiltonian H b B p=replacementPrescription c r R a b l u hc G p := by
  have hb0 : 0≤b := (sq_nonneg r).trans (hra.trans hab).le
  by_cases he : ‖p.2.1‖≤b
  · rw [stationaryHamiltonian,exteriorCutoff_one b B hb0 hbB p he,one_mul,hH p hp]
  · rw [stationaryHamiltonian,hH p hp,exteriorPrescription_zero c r R a b l u hc hG hl hra hab hsub hInj p hp (lt_of_not_ge he),mul_zero]

theorem stationaryHamiltonian_zero_nhds (H : ℝ × P→ℝ) (b B : ℝ) (hb : 0≤b) (hbB : b<B)
    (p : ℝ × P) (hp : B<‖p.2.1‖) :
    stationaryHamiltonian H b B =ᶠ[𝓝 p] 0 := by
  have hO : IsOpen {q : ℝ × P | B<‖q.2.1‖} := isOpen_lt continuous_const ((continuous_fst.comp continuous_snd).norm)
  filter_upwards [hO.mem_nhds hp] with q hq
  change B<‖q.2.1‖ at hq
  simp [stationaryHamiltonian,exteriorCutoff_zero b B hb hbB q hq.le]

theorem stationaryHamiltonian_field_zero (H : ℝ × P→ℝ) (b B : ℝ) (hb : 0≤b) (hbB : b<B)
    (p : ℝ × P) (hp : B<‖p.2.1‖) : spatialHamiltonianField (stationaryHamiltonian H b B) p=0 := by
  have hh := stationaryHamiltonian_zero_nhds H b B hb hbB p hp
  have hD : fderiv ℝ (stationaryHamiltonian H b B) p=0 :=
    (hh.fderiv_eq).trans ((hasFDerivAt_const (0:ℝ) p).fderiv)
  simp [spatialHamiltonianField,hD,darbouxHamiltonianVector,realFormCoeff]

#print axioms stationaryHamiltonian_preserves
#print axioms stationaryHamiltonian_field_zero
end ThomasYauPrimitive
