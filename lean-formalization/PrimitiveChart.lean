import LocalCurvePrimitive
open scoped Topology
noncomputable section
open Set Metric
open ThomasYauProjection ThomasYauClosedPaths
namespace ThomasYauPrimitive

structure PrimitiveChart (c : ℝ) where
  source : Set (Curve c)
  target : Set ℂ
  source_open : IsOpen source
  target_open : IsOpen target
  chart : source ≃ₜ target
  X : ℂ→ℂ
  Y : ℂ→ℂ
  dx : ℂ→ℂ
  dy : ℂ→ℂ
  F : ℂ→ℂ
  coord : (ℂ × ℂ) → ℂ
  coord_eq : ∀ p : source, coord p.val.val=(chart p).val
  coord_diff : ∀ p : source, DifferentiableAt ℂ coord p.val.val
  coordinates : ∀ z : target, ((chart.symm z).val.val.1, (chart.symm z).val.val.2)=(X z,Y z)
  dX : ∀ z∈target, HasDerivAt X (dx z) z
  dY : ∀ z∈target, HasDerivAt Y (dy z) z
  primitive : ∀ z∈target, HasDerivAt F (Y z*dx z) z

def directSheet (c : ℝ) (U : Set ℂ) (g : ℂ→ℂ) : Set (Curve c) :=
  {p | p.val.1∈U ∧ p.val.2=g p.val.1}
theorem directSheet_open (c : ℝ) (U : Set ℂ) (g : ℂ→ℂ) (hU : IsOpen U)
    (hg : ContinuousOn g U) (hs : ∀ x∈U, g x ^2=Q c x) (hn : ∀ x∈U, g x≠0) :
    IsOpen (directSheet c U g) := by
  have hcomp : (sheetSet c U g)ᶜ=sheetSet c U (fun x => -g x) := by
    ext p
    change (¬p.val.val.2=g p.val.val.1) ↔ p.val.val.2= -g p.val.val.1
    have hp : p.val.val.2^2=g p.val.val.1^2 := p.val.property.trans (hs _ p.property).symm
    rcases (square_fiber_exact _ _).mp hp with h|h
    · rw [h]
      simp only [not_true_eq_false, false_iff]
      intro he
      have h0 : (2:ℂ)*g p.val.val.1=0 := by linear_combination he
      exact hn _ p.property ((mul_eq_zero.mp h0).resolve_left (by norm_num))
    · rw [h]
      simp only [eq_self_iff_true,iff_true]
      intro he
      have h0 : (2:ℂ)*g p.val.val.1=0 := by linear_combination -he
      exact hn _ p.property ((mul_eq_zero.mp h0).resolve_left (by norm_num))
  have hopen : IsOpen (sheetSet c U g) := by
    rw [← compl_compl (sheetSet c U g),hcomp]
    exact (sheet_closed c U _ hg.neg).isOpen_compl
  have hbase : IsOpen {p : Curve c | p.val.1∈U} :=
    hU.preimage (continuous_fst.comp continuous_subtype_val)
  have him : IsOpen ((Subtype.val : Over c U → Curve c) '' sheetSet c U g) :=
    hbase.isOpenMap_subtype_val _ hopen
  convert him using 1
  ext p
  constructor
  · rintro ⟨hp,he⟩
    exact ⟨⟨p,hp⟩,he,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property,hq⟩
def directSheetHomeo (c : ℝ) (U : Set ℂ) (g : ℂ→ℂ)
    (hg : ContinuousOn g U) (hs : ∀ x∈U, g x^2=Q c x) :
    directSheet c U g ≃ₜ U where
  toFun := fun p => ⟨p.val.val.1,p.property.1⟩
  invFun := fun z => ⟨⟨(z.val,g z.val),hs _ z.property⟩,z.property,rfl⟩
  left_inv := by
    intro p
    apply Subtype.ext
    apply Subtype.ext
    exact Prod.ext rfl p.property.2.symm
  right_inv := fun p => Subtype.ext rfl
  continuous_toFun := Continuous.subtype_mk (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)) _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk (continuousOn_iff_continuous_restrict.mp hg)

theorem curve_nonbranch_chart (c : ℝ) (p : Curve c) (hp : Q c p.val.1≠0) :
    ∃ C : PrimitiveChart c, p∈C.source := by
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
  refine ⟨C,?_⟩
  exact ⟨haU,hga.symm⟩

def directBranch (c : ℝ) (U V : Set ℂ) (g : ℂ→ℂ) : Set (Curve c) :=
  {p | p.val.1∈U ∧ p.val.2/g p.val.1∈V}
theorem directBranch_open (c : ℝ) (U V : Set ℂ) (g : ℂ→ℂ)
    (hU : IsOpen U) (hV : IsOpen V) (hg : ContinuousOn g U) (hn : ∀ x∈U,g x≠0) :
    IsOpen (directBranch c U V g) := by
  have hg' : Continuous (fun p : Over c U => g p.val.val.1) :=
    (continuousOn_iff_continuous_restrict.mp hg).comp (continuous_projection c U)
  have hcoord : Continuous (fun p : Over c U => p.val.val.2/g p.val.val.1) :=
    (by fun_prop : Continuous (fun p : Over c U => p.val.val.2)).div hg' (fun p => hn _ p.property)
  have hS := hV.preimage hcoord
  have hbase : IsOpen {p : Curve c | p.val.1∈U} :=
    hU.preimage (continuous_fst.comp continuous_subtype_val)
  have him := hbase.isOpenMap_subtype_val _ hS
  convert him using 1
  ext p
  constructor
  · rintro ⟨hp,hv⟩
    exact ⟨⟨p,hp⟩,hv,rfl⟩
  · rintro ⟨q,hq,rfl⟩
    exact ⟨q.property,hq⟩

def directBranchHomeo (c : ℝ) (a : ℂ) (U V : Set ℂ) (g : ℂ→ℂ)
    (hg : ContinuousOn g U) (hn : ∀ x∈U,g x≠0)
    (hs : ∀ x∈U, Q c x=(x-a)*(g x)^2)
    (hVU : ∀ w∈V,a+w^2∈U) : directBranch c U V g ≃ₜ V where
  toFun := fun p => ⟨p.val.val.2/g p.val.val.1,p.property.2⟩
  invFun := fun w => ⟨⟨(a+w.val^2,w.val*g (a+w.val^2)),by change (w.val*g (a+w.val^2))^2=Q c (a+w.val^2); rw [mul_pow,hs _ (hVU _ w.property)]; ring⟩,
    hVU _ w.property,by rw [mul_div_cancel_right₀ _ (hn _ (hVU _ w.property))]; exact w.property⟩
  left_inv := by
    intro p
    have hsq : (p.val.val.2/g p.val.val.1)^2=p.val.val.1-a := by
      rw [div_pow]
      rw [show p.val.val.2^2=Q c p.val.val.1 from p.val.property,hs _ p.property.1,mul_div_cancel_right₀ _ (pow_ne_zero _ (hn _ p.property.1))]
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · change a+(p.val.val.2/g p.val.val.1)^2=p.val.val.1
      rw [hsq]; ring
    · change (p.val.val.2/g p.val.val.1)*g (a+(p.val.val.2/g p.val.val.1)^2)=p.val.val.2
      rw [hsq,show a+(p.val.val.1-a)=p.val.val.1 by ring,div_mul_cancel₀ _ (hn _ p.property.1)]
  right_inv := by
    intro w
    apply Subtype.ext
    exact mul_div_cancel_right₀ _ (hn _ (hVU _ w.property))
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hproj : Continuous (fun p : directBranch c U V g => (⟨p.val.val.1,p.property.1⟩ : U)) := by
      apply Continuous.subtype_mk
      fun_prop
    exact (by fun_prop : Continuous (fun p : directBranch c U V g => p.val.val.2)).div
      ((continuousOn_iff_continuous_restrict.mp hg).comp hproj) (fun p => hn _ p.property.1)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    have hproj : Continuous (fun w : V => (⟨a+w.val^2,hVU _ w.property⟩ : U)) := by
      apply Continuous.subtype_mk
      fun_prop
    exact (by fun_prop : Continuous (fun w : V=>a+w.val^2)).prodMk
      (continuous_subtype_val.mul ((continuousOn_iff_continuous_restrict.mp hg).comp hproj))

theorem curve_branch_chart (c : ℝ) (hc : 0<c) (p : Curve c) (hp : Q c p.val.1=0) :
    ∃ C : PrimitiveChart c, p∈C.source := by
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
      convert (hasDerivAt_const w a).add ((hasDerivAt_id w).pow 2) using 1 <;> simp
    dY := fun w hw => ((hY w hw.2).differentiableAt (hA.mem_nhds hw.2)).hasDerivAt
    primitive := fun w hw => hF w hw.1 }
  have hy : p.val.2=0 := pow_eq_zero (p.property.trans hp)
  refine ⟨C,haU,?_⟩
  simpa [hy] using h0V
theorem actual_primitive_chart_cover (c : ℝ) (hc : 0<c) (p : Curve c) :
    ∃ C : PrimitiveChart c, p∈C.source := by
  by_cases hp : Q c p.val.1=0
  · exact curve_branch_chart c hc p hp
  · exact curve_nonbranch_chart c p hp
#print axioms directSheetHomeo
#print axioms directBranchHomeo
#print axioms actual_primitive_chart_cover
end ThomasYauPrimitive
end
