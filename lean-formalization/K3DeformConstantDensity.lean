import K3DeformVerticalChart
noncomputable section
open scoped ContDiff Topology ComplexConjugate
open Set Filter Function Topology Metric MeasureTheory ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

theorem rho_constant_inner (t : ℂ) (ht : ‖t‖≤1/8) : rho t=rho 0 := by
  have h1 : baseBump t=1 := baseBump.one_of_mem_closedBall (by simpa [baseBump,Metric.mem_closedBall,dist_eq_norm] using ht)
  have h0 : baseBump (0:ℂ)=1 := baseBump.one_of_mem_closedBall (by simp [baseBump])
  simp [rho,ContDiffBump.normed_def,h1,h0]

def baseShearMap (a : ℂ) (x : H) : H := (x.1,x.2+a*star x.1)

theorem baseShearMap_cancel (a : ℂ) (x : H) : baseShearMap (-a) (baseShearMap a x)=x := by
  simp [baseShearMap,Prod.ext_iff]

def baseShearEquiv (a : ℂ) : H ≃L[ℝ] H :=
  (show H ≃ₗ[ℝ] H from {
    toFun := baseShearMap a
    invFun := baseShearMap (-a)
    map_add' := by intro x y; simp [baseShearMap,Prod.ext_iff]; ring
    map_smul' := by intro r x; simp [baseShearMap,Complex.real_smul,Prod.ext_iff]; ring
    left_inv := baseShearMap_cancel a
    right_inv := by intro x; simpa only [neg_neg] using baseShearMap_cancel (-a) x }).toContinuousLinearEquiv

theorem baseShearEquiv_apply (a : ℂ) (x : H) : baseShearEquiv a x=baseShearMap a x := rfl

theorem baseShear_wedge (r : ℝ) (u v : H) :
    wedge (baseShearMap (Complex.I*(r:ℂ)/2) u) (baseShearMap (Complex.I*(r:ℂ)/2) v)
      =wedge u v+((r*area u.1 v.1:ℝ):ℂ) := by
  rw [Complex.ofReal_mul,area_as_complex]
  unfold baseShearMap wedge
  dsimp
  ring

-- The actual original bump is known to be constant on its inner closed
-- ball, despite its generic (not proven radial) definition. These are
-- explicit real-linear complex-Darboux charts over any constant-density
-- piece after the true vertical coordinate straightening.
theorem actual_constant_density_normalization (k : ℂ) (hk : k≠0) (p : Packet)
    (e : PartialHomeomorph H H) (hB : e.source⊆p.B)
    (he : ∀ x, (e x).1=packetBaseCoord p x)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (b : H) (hb : b∈e.target) (r : ℝ)
    (hr : ∀ x∈e.target, Real.sqrt 3*density p.kind x.1=r) :
    ∃ g : PartialHomeomorph H H, b∈g.source ∧ g.source⊆e.target ∧
      (∀ x, (g x).1=x.1) ∧ ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
      ∀ x∈g.source, ∀ u v : H,
        deformedOmega k p (e.symm x) (fderiv ℂ e.symm x u) (fderiv ℂ e.symm x v)=
          wedge (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  obtain ⟨g,hg,hgB,hgf,hgs,hgt,hw⟩ := actual_vertical_straightening k hk p e hB he hs ht b hb
  let A := baseShearEquiv (Complex.I*(r:ℂ)/2)
  let G := g.trans A.toHomeomorph.toPartialHomeomorph
  have hGs : G.source=g.source := by ext x; simp [G]
  have hGt : G.target=A.symm ⁻¹' g.target := by ext x; simp [G]
  have hG : (G:H→H) = A ∘ g := rfl
  have hGi : (G.symm:H→H)= g.symm ∘ A.symm := rfl
  have hgsR : ContDiffOn ℝ 1 g g.source := hgs.restrict_scalars ℝ
  have hgtR : ContDiffOn ℝ 1 g.symm g.target := hgt.restrict_scalars ℝ
  refine ⟨G,by rwa [hGs],by rwa [hGs],?_,?_,?_,?_⟩
  · intro x
    rw [hG]
    change (baseShearMap _ (g x)).1=x.1
    exact hgf x
  · rw [hGs,hG]
    exact A.contDiff.comp_contDiffOn hgsR
  · rw [hGt,hGi]
    exact hgtR.comp A.symm.contDiff.contDiffOn (fun _ h=>h)
  · intro x hx u v
    rw [hGs] at hx
    have hd := (hgs.contDiffAt (g.open_source.mem_nhds hx)).differentiableAt (by norm_num)
    have hcomp := A.toContinuousLinearMap.hasFDerivAt.comp x (hd.hasFDerivAt.restrictScalars ℝ)
    have heD : fderiv ℝ G x=(A.toContinuousLinearMap.comp ((fderiv ℂ g x).restrictScalars ℝ)) := by
      rw [hG]
      exact hcomp.fderiv
    have hfst (w : H) : (fderiv ℂ g x w).1=w.1 := by
      have hD := (fstC.hasFDerivAt.comp x hd.hasFDerivAt)
      have hEq : (fstC ∘ g)=(fstC:H→ℂ) := funext hgf
      rw [hEq] at hD
      have h' := hD.unique fstC.hasFDerivAt
      exact congrArg (fun L : H→L[ℂ]ℂ=>L w) h'
    rw [hw x hx,hr x (hgB hx),heD]
    change wedge (fderiv ℂ g x u) (fderiv ℂ g x v)+_=
      wedge (baseShearMap _ (fderiv ℂ g x u)) (baseShearMap _ (fderiv ℂ g x v))
    rw [baseShear_wedge,hfst,hfst]

#print axioms rho_constant_inner
#print axioms actual_constant_density_normalization
end ThomasYauDeform
