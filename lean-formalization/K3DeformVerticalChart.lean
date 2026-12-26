import K3DeformVerticalC1
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology Metric ThomasYauAtlas ThomasYauCuspChart ThomasYauResidueTransition
namespace ThomasYauDeform

theorem verticalStraightening_local_chart (c : H→ℂ) (b : H) (R : ℝ) (hR : 0<R)
    (hc : ContDiffOn ℂ ∞ c (ball b R)) (hn : ∀ x∈ball b R, c x≠0) :
    ∃ e : PartialHomeomorph H H,
      b∈e.source ∧ e.source⊆ball b R ∧ (e:H→H)=verticalStraightening c b ∧
      ContDiffOn ℂ 1 e e.source ∧ ContDiffOn ℂ 1 e.symm e.target ∧
      ∀ x∈e.source, ∀ u v : H,
        wedge (fderiv ℂ e x u) (fderiv ℂ e x v)=c x*wedge u v := by
  let f := verticalStraightening c b
  have hb : b∈ball b R := mem_ball_self hR
  have hf := verticalStraightening_C1 c b R hc
  have hw (x : H) (hx : x∈ball b R) := verticalStraightening_wedge c b x R hc hx
  have hI (x : H) (hx : x∈ball b R) : Injective (fderiv ℂ f x) :=
    wedge_linear_injective _ _ (hn x hx) (hw x hx)
  let L := fderiv ℂ f b
  let A := (LinearEquiv.ofBijective L.toLinearMap ⟨hI b hb,LinearMap.surjective_of_injective (hI b hb)⟩).toContinuousLinearEquiv
  have hA : A.toContinuousLinearMap=L := by apply ContinuousLinearMap.ext; intro x; rfl
  have hd := (hf.contDiffAt (isOpen_ball.mem_nhds hb)).differentiableAt (by norm_num)
  have hstrict := (hf.contDiffAt (isOpen_ball.mem_nhds hb)).hasStrictFDerivAt' hd.hasFDerivAt (by norm_num)
  change HasStrictFDerivAt f L b at hstrict
  rw [←hA] at hstrict
  let e₀ := hstrict.toPartialHomeomorph f
  let e := e₀.restrOpen (ball b R) isOpen_ball
  have he : (e:H→H)=f := hstrict.toPartialHomeomorph_coe
  have hsrc : b∈e.source := ⟨hstrict.mem_toPartialHomeomorph_source,hb⟩
  have hB : e.source⊆ball b R := fun _ h=>h.2
  have hs : ContDiffOn ℂ 1 e e.source := by rw [he]; exact hf.mono hB
  refine ⟨e,hsrc,hB,he,hs,?_,fun x hx u v=>by rw [he]; exact hw x (hB hx) u v⟩
  intro y hy
  have hx := hB (e.map_target hy)
  let D := fderiv ℂ f (e.symm y)
  let B := (LinearEquiv.ofBijective D.toLinearMap ⟨hI _ hx,LinearMap.surjective_of_injective (hI _ hx)⟩).toContinuousLinearEquiv
  have hB' : B.toContinuousLinearMap=D := by apply ContinuousLinearMap.ext; intro x; rfl
  have hd' : HasFDerivAt e B.toContinuousLinearMap (e.symm y) := by
    rw [he,hB']
    exact ((hf.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num)).hasFDerivAt
  exact (e.contDiffAt_symm hy hd' (hs.contDiffAt (e.open_source.mem_nhds (e.map_target hy)))).contDiffWithinAt

-- At every adapted chart point, the actual coefficient is straightened.
-- The standard complex wedge replaces c, while the same original real
-- base density is unchanged. No radiality or new bump is assumed.
theorem actual_vertical_straightening (k : ℂ) (hk : k≠0) (p : Packet)
    (e : PartialHomeomorph H H) (hB : e.source⊆p.B)
    (he : ∀ x, (e x).1=packetBaseCoord p x)
    (hs : ContDiffOn ℂ ∞ e e.source) (ht : ContDiffOn ℂ ∞ e.symm e.target)
    (b : H) (hb : b∈e.target) :
    ∃ g : PartialHomeomorph H H, b∈g.source ∧ g.source⊆e.target ∧
      (∀ x, (g x).1=x.1) ∧ ContDiffOn ℂ 1 g g.source ∧ ContDiffOn ℂ 1 g.symm g.target ∧
      ∀ x∈g.source, ∀ u v : H,
        deformedOmega k p (e.symm x) (fderiv ℂ e.symm x u) (fderiv ℂ e.symm x v)=
          wedge (fderiv ℂ g x u) (fderiv ℂ g x v)+
            ((Real.sqrt 3*density p.kind x.1*area u.1 v.1:ℝ):ℂ) := by
  obtain ⟨R,hR,hsub⟩ := Metric.isOpen_iff.mp e.open_target b hb
  let c := adaptedCoefficient k p e
  have hc := (adaptedCoefficient_smooth k p e hB ht).mono hsub
  have hn : ∀ x∈ball b R, c x≠0 := fun x hx=>adaptedCoefficient_ne k hk p e hB hs ht x (hsub hx)
  obtain ⟨g,hg,hgB,hgf,hgs,hgt,hw⟩ := verticalStraightening_local_chart c b R hR hc hn
  refine ⟨g,hg,hgB.trans hsub,fun x=>by rw [hgf]; rfl,hgs,hgt,?_⟩
  intro x hx u v
  rw [actual_adapted_deformed_form k p e hB he hs ht x u v (hsub (hgB hx)),hw x hx]

#print axioms verticalStraightening_local_chart
#print axioms actual_vertical_straightening
end ThomasYauDeform
