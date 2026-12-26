import K3DeformConstantDensity
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology Metric ThomasYauAtlas ThomasYauCuspChart
namespace ThomasYauDeform

theorem inner_density_eq (p : Packet) (hp : p.kind=Kind.W ∨ p.kind=Kind.Y)
    (t : ℂ) (ht : ‖t‖<1/8) :
    Real.sqrt 3*density p.kind t=Real.sqrt 3*rho 0 := by
  rcases hp with h|h <;> rw [h] <;> exact congrArg (fun a=>Real.sqrt 3*a) (rho_constant_inner t ht.le)

-- Actual new real C1 coordinates on every packet point over the inner
-- disk of the same original normalized bump; pulled back wedge is the
-- exact original deformed complex two-form.
theorem actual_inner_disk_coordinates (k : ℂ) (hk : k≠0) (p : Packet)
    (hp : p.kind=Kind.W ∨ p.kind=Kind.Y) (z : H) (hz : z∈p.B)
    (hn : ‖packetBaseCoord p z‖<1/8) :
    ∃ e g : PartialHomeomorph H H,
      z∈e.source ∧ e.source⊆p.B ∧ e z∈g.source ∧ g.source⊆e.target ∧
      (∀ x, (e x).1=packetBaseCoord p x) ∧
      (∀ x, (g x).1=x.1) ∧ ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      ContDiffOn ℝ 1 g g.source ∧ ContDiffOn ℝ 1 g.symm g.target ∧
      ∀ x∈g.source, ∀ u v : H,
        deformedOmega k p (e.symm x) (fderiv ℂ e.symm x u) (fderiv ℂ e.symm x v)=
          wedge (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  have hnc : (packetBaseCoord p z)^12≠1 := by
    intro h
    have h' := norm_critical_value _ h
    linarith
  obtain ⟨e,he,hB,hf,hs,ht⟩ := base_adapted_chart_of_surjective p z hz (base_regular_of_not_critical_value p z hz hnc)
  let V : Set H := {x : H | ‖x.1‖<1/8}
  have hV : IsOpen V := isOpen_lt continuous_fst.norm continuous_const
  let E := (e.symm.restrOpen V hV).symm
  have hEt : E.target=e.target∩V := rfl
  have hEs : E.source⊆e.source := by
    intro x hx
    exact hx.1
  have hE : (E:H→H)=e := rfl
  have hEi : (E.symm:H→H)=e.symm := rfl
  have hEz : z∈E.source := by
    have h : e z∈e.target∩V := ⟨e.map_source he,by change ‖(e z).1‖<1/8; rwa [hf]⟩
    have h' := E.map_target (show e z∈E.target from h)
    change e.symm (e z)∈E.source at h'
    rwa [e.left_inv he] at h'
  have hEf : ∀ x, (E x).1=packetBaseCoord p x := hf
  have hEsm : ContDiffOn ℂ ∞ E E.source := by rw [hE]; exact hs.mono hEs
  have hEsm' : ContDiffOn ℂ ∞ E.symm E.target := by rw [hEi,hEt]; exact ht.mono inter_subset_left
  have hconst : ∀ x∈E.target, Real.sqrt 3*density p.kind x.1=Real.sqrt 3*rho 0 :=
    fun x hx=>inner_density_eq p hp _ hx.2
  obtain ⟨g,hg,hgB,hgf,hgs,hgt,hw⟩ := actual_constant_density_normalization k hk p E (hEs.trans hB)
    hEf hEsm hEsm' (E z) (E.map_source hEz) _ hconst
  exact ⟨E,g,hEz,hEs.trans hB,hg,hgB,hEf,hgf,hEsm,hEsm',hgs,hgt,hw⟩

#print axioms actual_inner_disk_coordinates
end ThomasYauDeform
