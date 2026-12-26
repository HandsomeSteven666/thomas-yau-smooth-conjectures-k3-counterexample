import K3JointFluxSmooth
import K3ActualAnnulusVelocity
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem jointDerivative_split (g : ℝ × ℂ→P) (t : ℝ) (z v : ℂ)
    (hg : DifferentiableAt ℝ g (t,z)) :
    fderiv ℝ g (t,z) (1,v)=
      deriv (fun s : ℝ=>g (s,z)) t + fderiv ℝ (fun w : ℂ=>g (t,w)) z v := by
  have ht : HasDerivAt (fun s : ℝ=>(s,z)) (1,0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t z)
  have hv : HasFDerivAt (fun w : ℂ=>(t,w)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z :=
    (hasFDerivAt_const t z).prodMk (hasFDerivAt_id z)
  have hT := hg.hasFDerivAt.comp_hasDerivAt t ht
  have hV := hg.hasFDerivAt.comp z hv
  have h1 : deriv (fun s : ℝ=>g (s,z)) t = fderiv ℝ g (t,z) (1,0) := hT.deriv
  have h2 : fderiv ℝ (fun w : ℂ=>g (t,w)) z v = fderiv ℝ g (t,z) (0,v) :=
    congrArg (fun L : ℂ→L[ℝ]P=>L v) hV.fderiv
  rw [h1,h2,←map_add]
  congr 1
  simp

def jointCutoffGraph (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (p : ℝ × ℂ) : P := (p.2^2,cutoffTimeY c r R a b hc G p.2 p.1)

theorem jointCutoffGraph_smooth (c r R a b : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) : ContDiffOn ℝ ∞ (jointCutoffGraph c r R a b hc G) (annulusJointDomain c R) :=
  cutoffJointGraph_smooth c r R a b hc hG

theorem jointCutoffGraph_value (c r R a b : ℝ) (hc : 0<c) (G : Curve c→ℝ)
    (s : ℝ) (hs : s≠0) (w : ℂ) :
    jointCutoffGraph c r R a b hc G (s,w)=normalizedGraph c s r R a b hc hs G w := by
  simp [jointCutoffGraph,normalizedGraph,cutoffTimeY,hs]

theorem jointCutoffGraph_fderiv (c r R a b : ℝ) (hc : 0<c) {G : Curve c→ℝ}
    (hG : ActualRealExact c G) (s : ℝ) (hs : s≠0) (w v : ℂ)
    (hw : w∈annulusGood c s) (hR : (R:ℂ)∈annulusGood c s) :
    fderiv ℝ (jointCutoffGraph c r R a b hc G) (s,w) (1,v)=
      annulusVelocity c s R a b hc hs G w+annulusTangent c s r R a b hc hs G w v := by
  have hp : (s,w)∈annulusJointDomain c R := ⟨hs,hw,hR⟩
  have hD := ((jointCutoffGraph_smooth c r R a b hc hG (s,w) hp).contDiffAt
    ((annulusJointDomain_open c R).mem_nhds hp)).differentiableAt (by simp)
  rw [jointDerivative_split _ s w v hD]
  have ht := (hasDerivAt_const s (w^2)).prodMk (cutoffTimeY_deriv c s r R a b hc hs hG w hR hw)
  have ht' : HasDerivAt (fun t : ℝ=>jointCutoffGraph c r R a b hc G (t,w))
      (annulusVelocity c s R a b hc hs G w) s := ht
  have hy := ((normalizedCutoff_smooth c s r R a b hc hs hG w hw).contDiffAt
    ((annulusGood_open c s).mem_nhds hw)).differentiableAt (by simp)
  have hx := ((hasDerivAt_id w).pow 2).complexToReal_fderiv
  have hd := hx.prodMk hy.hasFDerivAt
  have he : (fun z : ℂ=>jointCutoffGraph c r R a b hc G (s,z)) =
      normalizedGraph c s r R a b hc hs G := funext (jointCutoffGraph_value c r R a b hc G s hs)
  rw [ht'.deriv,he,show fderiv ℝ (normalizedGraph c s r R a b hc hs G) w=_
    from hd.fderiv]
  congr 1
  apply Prod.ext <;> simp [annulusTangent,one_mul]

#print axioms jointDerivative_split
#print axioms jointCutoffGraph_fderiv
end ThomasYauPrimitive
