import K3LocalHamiltonianField
open scoped Topology ContDiff
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths
noncomputable section
namespace ThomasYauPrimitive

theorem curve_nonbranch_chart_ambient_smooth (c : ℝ) (p : Curve c) (hp : Q c p.val.1≠0) :
    ∃ C : PrimitiveChart c, p∈C.source ∧ ∃ W : Set (ℂ × ℂ), IsOpen W ∧ p.val∈W ∧ ContDiffOn ℝ ∞ C.coord W := by
  let a := p.val.1
  let y := p.val.2
  let R := Q c
  have hR : Differentiable ℂ R := by unfold R Q; fun_prop
  let g : ℂ→ℂ := fun x => y*root (R x/R a)
  have hg : DifferentiableOn ℂ g (sqrtDomain R a) := by
    intro x hx
    have hslit : R x/R a∈Complex.slitPlane := Or.inl hx
    unfold g root
    exact ((differentiableAt_const _).mul (((hR x).div_const _).cpow_const hslit)).differentiableWithinAt
  have hga : g a=y := by simp [g,root,R,a,hp]
  have hda : a∈sqrtDomain R a := sqrtDomain_mem hp
  have hdo := sqrtDomain_open hR.continuous a
  obtain ⟨r,hr,F,hF⟩ := analytic_local_primitive (hg.analyticAt (hdo.mem_nhds hda))
  let U : Set ℂ := Metric.ball a r ∩ sqrtDomain R a
  have hU : IsOpen U := isOpen_ball.inter hdo
  have haU : a∈U := ⟨Metric.mem_ball_self hr,hda⟩
  have hgu : DifferentiableOn ℂ g U := hg.mono inter_subset_right
  have hs : ∀ x∈U, g x ^2=Q c x := by
    intro x hx
    unfold g
    rw [mul_pow,show y^2=Q c a from p.property,root_sq,mul_div_cancel₀ _ hp]
  have hn : ∀ x∈U, g x≠0 := by
    intro x hx he
    have hz : Q c x=0 := by simpa [he] using (hs x hx).symm
    have hpos := hx.2
    change 0<(Q c x/Q c a).re at hpos
    simp [hz] at hpos
  let C : PrimitiveChart c := {
    source := directSheet c U g
    target := U
    source_open := directSheet_open c U g hU hgu.continuousOn hs hn
    target_open := hU
    chart := directSheetHomeo c U g hgu.continuousOn hs
    X := id
    Y := g
    dx := fun _ => 1
    dy := deriv g
    F := F
    coord := Prod.fst
    coord_eq := fun _ => rfl
    coord_diff := fun _ => differentiableAt_fst
    coordinates := fun _ => rfl
    dX := fun z _ => hasDerivAt_id z
    dY := fun z hz => ((hgu z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
    primitive := fun z hz => by simpa using hF z hz.1 }
  refine ⟨C,⟨haU,hga.symm⟩,univ,isOpen_univ,mem_univ _,?_⟩
  exact contDiff_fst.contDiffOn

theorem curve_branch_chart_ambient_smooth (c : ℝ) (hc : 0<c) (p : Curve c) (hp : Q c p.val.1=0) :
    ∃ C : PrimitiveChart c, p∈C.source ∧ ∃ W : Set (ℂ × ℂ), IsOpen W ∧ p.val∈W ∧ ContDiffOn ℝ ∞ C.coord W := by
  let a := p.val.1
  obtain ⟨R,hR,hRn,hRfact⟩ := actual_branch_factor c hc a hp
  let U := sqrtDomain R a
  let g := sqrtBranch R a
  have hU : IsOpen U := sqrtDomain_open hR.continuous a
  have haU : a∈U := sqrtDomain_mem hRn
  have hg : DifferentiableOn ℂ g U := sqrtBranch_diff hR a
  have hn : ∀ x∈U,g x≠0 := by
    intro x hx he
    have h0 : R x=0 := by simpa [g,he] using (sqrtBranch_sq hRn x).symm
    change 0<(R x/R a).re at hx
    simp [h0] at hx
  have hsq : ∀ x∈U,Q c x=(x-a)*(g x)^2 := by
    intro x _
    rw [hRfact]
    unfold g
    rw [sqrtBranch_sq hRn]
  let A : Set ℂ := (fun w : ℂ => a+w^2) ⁻¹' U
  have hA : IsOpen A := hU.preimage (by fun_prop)
  have h0A : (0:ℂ)∈A := by simpa [A] using haU
  let X : ℂ→ℂ := fun w => a+w^2
  let Y : ℂ→ℂ := fun w => w*g (X w)
  have hY : DifferentiableOn ℂ Y A := by
    intro w hw
    have hd : DifferentiableAt ℂ g (X w) := (hg _ hw).differentiableAt (hU.mem_nhds hw)
    have hX : DifferentiableAt ℂ X w := by unfold X; fun_prop
    exact (differentiableAt_id.mul (hd.comp w hX)).differentiableWithinAt
  let k : ℂ→ℂ := fun w => Y w*(2*w)
  have hk : DifferentiableOn ℂ k A := hY.mul (by unfold DifferentiableOn; fun_prop)
  obtain ⟨r,hr,F,hF⟩ := analytic_local_primitive (hk.analyticAt (hA.mem_nhds h0A))
  let V := Metric.ball (0:ℂ) r∩A
  have hV : IsOpen V := isOpen_ball.inter hA
  have h0V : (0:ℂ)∈V := ⟨Metric.mem_ball_self hr,h0A⟩
  have hVU : ∀ w∈V,a+w^2∈U := fun w hw => hw.2
  let C : PrimitiveChart c := {
    source := directBranch c U V g
    target := V
    source_open := directBranch_open c U V g hU hV hg.continuousOn hn
    target_open := hV
    chart := directBranchHomeo c a U V g hg.continuousOn hn hsq hVU
    X := X
    Y := Y
    dx := fun w=>2*w
    dy := deriv Y
    F := F
    coord := fun q => q.2/g q.1
    coord_eq := fun _ => rfl
    coord_diff := by
      intro p
      have hd := (hg _ p.property.1).differentiableAt (hU.mem_nhds p.property.1)
      have hd' : DifferentiableAt ℂ (fun q : ℂ × ℂ => g q.1) p.val.val := hd.comp _ differentiableAt_fst
      simpa only [div_eq_mul_inv] using (differentiableAt_snd : DifferentiableAt ℂ (Prod.snd : ℂ × ℂ → ℂ) p.val.val).mul (hd'.inv (hn _ p.property.1))
    coordinates := fun _ => rfl
    dX := fun w hw => by
      unfold X
      convert (hasDerivAt_const w a).add ((hasDerivAt_id w).pow 2) using 1; simp
    dY := fun w hw => ((hY w hw.2).differentiableAt (hA.mem_nhds hw.2)).hasDerivAt
    primitive := fun w hw => hF w hw.1 }
  have hy : p.val.2=0 := pow_eq_zero (p.property.trans hp)
  refine ⟨C,⟨haU,?_⟩,Prod.fst ⁻¹' U,hU.preimage continuous_fst,haU,?_⟩
  · simpa [hy] using h0V
  · have hgs : ContDiffOn ℝ ∞ g U := (hg.contDiffOn hU).restrict_scalars ℝ
    have hgs' : ContDiffOn ℝ ∞ (fun q : ℂ × ℂ=>g q.1) (Prod.fst ⁻¹' U) :=
      hgs.comp contDiff_fst.contDiffOn (fun q hq=>hq)
    have hn' : ∀ q∈Prod.fst ⁻¹' U, (fun q : ℂ × ℂ=>g q.1) q≠0 := fun q hq=>hn q.1 hq
    simpa only [div_eq_mul_inv] using (contDiff_snd.contDiffOn.mul (hgs'.inv hn'))

theorem actual_chart_ambient_smooth_cover (c : ℝ) (hc : 0<c) (p : Curve c) :
    ∃ C : PrimitiveChart c, p∈C.source ∧ ∃ W : Set (ℂ × ℂ), IsOpen W ∧ p.val∈W ∧ ContDiffOn ℝ ∞ C.coord W := by
  by_cases hp : Q c p.val.1=0
  · exact curve_branch_chart_ambient_smooth c hc p hp
  · exact curve_nonbranch_chart_ambient_smooth c p hp

#print axioms actual_chart_ambient_smooth_cover
end ThomasYauPrimitive
