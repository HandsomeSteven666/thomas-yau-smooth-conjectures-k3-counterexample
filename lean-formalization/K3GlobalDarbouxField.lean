import K3JointGlobalExtension
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

def spatialHamiltonianField (H : ℝ × P→ℝ) (p : ℝ × P) : P :=
    darbouxHamiltonianVector ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ ℝ P))

theorem spatialHamiltonianField_smooth (H : ℝ × P→ℝ) (hH : ContDiff ℝ ∞ H) :
    ContDiff ℝ ∞ (spatialHamiltonianField H) := by
  have hD := (contDiffOn_infty_iff_fderiv_of_isOpen isOpen_univ).mp hH.contDiffOn
  have hEval (v : ℝ × P) : ContDiffOn ℝ ∞ (fun p=>fderiv ℝ H p v) univ :=
    hD.2.clm_apply contDiffOn_const
  have hRe (v : ℝ × P) : ContDiffOn ℝ ∞ (fun p => (fderiv ℝ H p v : ℂ)) univ :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hEval v)
  have hI : ContDiffOn ℝ ∞ (fun _ : ℝ × P=>Complex.I) univ := contDiffOn_const
  have hy := ((hRe (0,(0,1))).sub ((hRe (0,(0,Complex.I))).mul hI)).neg
  have hx := (hRe (0,(1,0))).sub ((hRe (0,(Complex.I,0))).mul hI)
  exact contDiffOn_univ.mp (hy.prodMk hx)

theorem spatialHamiltonianField_support (H : ℝ × P→ℝ) :
    tsupport (spatialHamiltonianField H)⊆tsupport H := by
  apply closure_minimal _ isClosed_closure
  intro p hp
  by_contra hn
  have hD : fderiv ℝ H p=0 := by
    by_contra hd
    exact hn (support_fderiv_subset ℝ hd)
  exact hp (by simp [spatialHamiltonianField,hD,darbouxHamiltonianVector,realFormCoeff])

theorem spatialHamiltonianField_compact (H : ℝ × P→ℝ) (hH : HasCompactSupport H) :
    HasCompactSupport (spatialHamiltonianField H) :=
  hH.of_isClosed_subset isClosed_closure (spatialHamiltonianField_support H)

theorem spatialHamiltonianField_contract (H : ℝ × P→ℝ) (p : ℝ × P) (v : P) :
    (wedge (spatialHamiltonianField H p) v).re= -(fderiv ℝ H p) (0,v) :=
  darbouxHamiltonianVector_contract _ v

#print axioms spatialHamiltonianField_smooth
#print axioms spatialHamiltonianField_compact
#print axioms spatialHamiltonianField_contract
end ThomasYauPrimitive
