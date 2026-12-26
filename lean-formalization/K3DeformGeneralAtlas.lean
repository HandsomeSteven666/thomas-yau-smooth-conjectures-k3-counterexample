import K3DbarShear
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology Metric ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

-- First use the actual old complex base-adapted chart and vertical
-- primitive, then the general original chosen bump dbar shear. The
-- size restriction is local only (R chosen to contain the bump).
theorem actual_finite_density_normalization (k : ℂ) (hk : k≠0) (p : Packet)
    (hp : p.kind=Kind.W ∨ p.kind=Kind.Y)
    (e : PartialHomeomorph H H) (hB : e.source⊆p.B)
    (he : ∀ x, (e x).1=packetBaseCoord p x)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (b : H) (hb : b∈e.target) :
    ∃ g : PartialHomeomorph H H, b∈g.source ∧ g.source⊆e.target ∧
      (∀ x, (g x).1=x.1) ∧ ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
      ∀ x∈g.source, ∀ u v : H,
        deformedOmega k p (e.symm x) (fderiv ℂ e.symm x u) (fderiv ℂ e.symm x v)=
          wedge (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  obtain ⟨g,hg,hgB,hgf,hgs,hgt,hw⟩ := actual_vertical_straightening k hk p e hB he hs ht b hb
  let R : ℝ := ‖b.1‖+2
  let V : Set H := {x | ‖x.1‖+1<R}
  have hV : IsOpen V := isOpen_lt (continuous_fst.norm.add continuous_const) continuous_const
  let g₀ := g.restrOpen V hV
  have hG₀ : g₀.source=g.source∩V := rfl
  have hbV : b∈V := by change ‖b.1‖+1<‖b.1‖+2; linarith
  have hG₀b : b∈g₀.source := ⟨hg,hbV⟩
  have hG₀g : g₀.source⊆g.source := inter_subset_left
  have hG₀t : g₀.target⊆g.target := fun y hy=>hy.1
  have hG₀f : (g₀:H→H)=g := rfl
  have hG₀i : (g₀.symm:H→H)=g.symm := rfl
  let A := rhoShearHomeo R
  let G := g₀.trans A.toPartialHomeomorph
  have hGs : G.source=g₀.source := by ext x; simp [G]
  have hGt : G.target=A.symm ⁻¹' g₀.target := by ext x; simp [G]
  have hG : (G:H→H) = A ∘ g₀ := rfl
  have hGi : (G.symm:H→H)= g₀.symm ∘ A.symm := rfl
  have hgsR : ContDiffOn ℝ 1 g₀ g₀.source := (hgs.restrict_scalars ℝ).mono hG₀g
  have hgtR : ContDiffOn ℝ 1 g₀.symm g₀.target := (hgt.restrict_scalars ℝ).mono hG₀t
  refine ⟨G,by rwa [hGs],by rw [hGs]; exact hG₀g.trans hgB,?_,?_,?_,?_⟩
  · intro x
    rw [hG]
    change (rhoShear R (g x)).1=x.1
    exact hgf x
  · rw [hGs,hG]
    exact (rhoShear_C1 R).comp_contDiffOn hgsR
  · rw [hGt,hGi]
    exact hgtR.comp (rhoShearInv_C1 R).contDiffOn (fun _ h=>h)
  · intro x hx u v
    rw [hGs] at hx
    have hxg := hG₀g hx
    have hd := (hgs.contDiffAt (g.open_source.mem_nhds hxg)).differentiableAt (by norm_num)
    have hcomp := (rhoShear_deriv R (g x)).comp x (hd.hasFDerivAt.restrictScalars ℝ)
    have heD : fderiv ℝ G x=(rhoShearD R (g x)).comp ((fderiv ℂ g x).restrictScalars ℝ) := by
      rw [hG,hG₀f]
      exact hcomp.fderiv
    have hfst (w : H) : (fderiv ℂ g x w).1=w.1 := by
      have hD := (fstC.hasFDerivAt.comp x hd.hasFDerivAt)
      have hEq : (fstC ∘ g)=(fstC:H→ℂ) := funext hgf
      rw [hEq] at hD
      have h' := hD.unique fstC.hasFDerivAt
      exact congrArg (fun L : H→L[ℂ]ℂ=>L w) h'
    have hr : ‖(g x).1‖+1≤R := by rw [hgf]; exact hx.2.le
    have hρ : density p.kind x.1=rho x.1 := by rcases hp with h|h <;> rw [h] <;> rfl
    rw [hw x hxg,hρ,heD]
    change wedge (fderiv ℂ g x u) (fderiv ℂ g x v)+_=
      wedge (rhoShearD R (g x) (fderiv ℂ g x u)) (rhoShearD R (g x) (fderiv ℂ g x v))
    rw [←(rhoShear_deriv R (g x)).fderiv,actual_rho_shear_wedge _ _ _ _ hr,hfst,hfst,hgf]

#print axioms actual_finite_density_normalization
end ThomasYauDeform
