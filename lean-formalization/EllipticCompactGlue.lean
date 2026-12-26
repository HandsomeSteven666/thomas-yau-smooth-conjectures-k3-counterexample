import EllipticDiskOnePoint
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart ThomasYauGlue
namespace ThomasYauInner

theorem ellipticDiskMap_injective (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (Q : ℂ) (hQ : Q≠0) : Function.Injective (ellipticDiskMap c s R hc.1 hR Q hQ) := by
  intro z u h
  by_cases hz : z.val=0 <;> by_cases hu : u.val=0
  · exact Subtype.ext (hz.trans hu.symm)
  · simp [ellipticDiskMap,hz,hu] at h
  · simp [ellipticDiskMap,hz,hu] at h
  · rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz,ellipticDiskMap_ne _ _ _ _ _ _ _ _ hu] at h
    have he := OnePoint.coe_injective h
    have hw := (outerParam_bij c s R hc hR hss).1 (Subtype.ext he)
    have hh : Q/z.val=Q/u.val := congrArg (fun w : outerW R => w.val) hw
    apply Subtype.ext
    field_simp [hz,hu] at hh
    exact (hh.resolve_right hQ).symm

def innerOnePoint (c s R : ℝ) (p : innerPiece c s R) : OnePoint (Scaled c s) :=
  (⟨p.val,p.property.2⟩ : Scaled c s)

theorem scaled_locallyCompact (c s : ℝ) : LocallyCompactSpace (Scaled c s) := by
  apply IsClosed.locallyCompactSpace
  exact isClosed_eq (continuous_snd.pow 2) ((continuous_fst.add continuous_const).mul ((continuous_fst.pow 2).add continuous_const))

theorem ellipticCompactGlueHomeo (q : ℂ→ℂ) (hq : q 0≠0)
    (c s r R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hsub : fixedAnnulus r R⊆annulusGood c s) :
    Nonempty ((Quot (glueRel (ThomasYauCuspChart.innerBoundaryParam c s r R hr hrR hsub) (capBoundaryParam q R))) ≃ₜ
      OnePoint (Scaled c s)) := by
  let D := capDisk (q 0) R
  let f := innerOnePoint c s R
  let g := ellipticDiskMap c s R hc.1 (hr.trans hrR) (q 0) hq
  let i := ThomasYauCuspChart.innerBoundaryParam c s r R hr hrR hsub
  let j := capBoundaryParam q R
  have hR : 0<R := hr.trans hrR
  have hss' : s^2≤R^2/4 := by nlinarith [show r^2≤R^2 by gcongr]
  haveI := scaled_locallyCompact c s
  haveI : CompactSpace (innerPiece c s R) := isCompact_iff_compactSpace.mp
    (innerPiece_compact c s R R ⟨hc.1.le,hc.2.le⟩ hR le_rfl hss')
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hf : Function.Injective f := fun p p' h => Subtype.ext (congrArg (fun z : Scaled c s => z.val) (OnePoint.coe_injective h))
  have hfc : Continuous f := OnePoint.continuous_coe.comp (continuous_subtype_val.subtype_mk _)
  have hg := ellipticDiskMap_injective c s R hc hR hss' (q 0) hq
  have hgc := ellipticDiskMap_cont c s R hc hR hss' (q 0) hq
  have hcomm (w : Metric.sphere (0:ℂ) R) : f (i w)=g (j w) := by
    have hn : ‖w.val‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using w.property
    have hw0 : w.val≠0 := norm_pos_iff.mp (hn.symm ▸ hR)
    have hj0 : (j w).val≠0 := div_ne_zero hq hw0
    change f (i w)=ellipticDiskMap c s R hc.1 hR (q 0) hq (j w)
    rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hj0]
    apply congrArg (fun x : Scaled c s => (x : OnePoint (Scaled c s)))
    apply Subtype.ext
    rw [outerParam_val]
    change scaledGraph c s w.val=scaledGraph c s (q 0/(q 0/w.val))
    rw [show q 0/(q 0/w.val)=w.val by field_simp [hq,hw0]]
  have hcross (p : innerPiece c s R) (z : D) : f p=g z ↔ ∃ w, i w=p ∧ j w=z := by
    constructor
    · intro h
      have hz : z.val≠0 := by
        intro hz
        change f p=ellipticDiskMap c s R hc.1 hR (q 0) hq z at h
        simp [ellipticDiskMap,hz,f,innerOnePoint] at h
      let w : outerW R := ⟨q 0/z.val,capDisk_inv_outer _ hq R hR z hz⟩
      have he : (⟨p.val,p.property.2⟩ : Scaled c s)=(outerParam c s R hc.1 hR w).val := by
        change f p=ellipticDiskMap c s R hc.1 hR (q 0) hq z at h
        rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz] at h
        exact OnePoint.coe_injective h
      have he' : p.val=scaledGraph c s w.val := by
        have hh := congrArg (fun a : Scaled c s => a.val) he
        change p.val=(outerParam c s R hc.1 hR w).val.val at hh
        rwa [outerParam_val] at hh
      have hwR : ‖w.val‖=R := by
        have hp := p.property.1
        rw [he'] at hp
        change ‖w.val^2‖≤R^2 at hp
        rw [norm_pow] at hp
        exact le_antisymm ((sq_le_sq₀ (norm_nonneg w.val) hR.le).mp hp) w.property
      let ww : Metric.sphere (0:ℂ) R := ⟨w.val,by simpa [Metric.mem_sphere,dist_zero_right] using hwR⟩
      have hi : i ww=p := Subtype.ext he'.symm
      have hj : j ww=z := hg ((hcomm ww).symm.trans (hi ▸ h))
      exact ⟨ww,hi,hj⟩
    · rintro ⟨w,rfl,rfl⟩
      exact hcomm w
  have hall : Set.range f ∪ Set.range g = (univ : Set (OnePoint (Scaled c s))) := by
    apply eq_univ_iff_forall.mpr
    intro p
    induction p using OnePoint.rec with
    | infty =>
      let z : D := ⟨0,by simp [D,capDisk,div_nonneg (norm_nonneg _) hR.le]⟩
      exact Or.inr ⟨z,by simp [g,ellipticDiskMap,z]⟩
    | coe p =>
      by_cases hp : ‖p.val.1‖≤R^2
      · exact Or.inl ⟨⟨p.val,hp,p.property⟩,rfl⟩
      · obtain ⟨w,hw⟩ := (outerParam_bij c s R hc hR hss').2 ⟨p,le_of_not_ge hp⟩
        have hw0 : w.val≠0 := norm_pos_iff.mp (hR.trans_le w.property)
        let z : D := ⟨q 0/w.val,by
          change q 0/w.val∈Metric.closedBall (0:ℂ) (‖q 0‖/R)
          rw [Metric.mem_closedBall,dist_zero_right,norm_div]
          exact div_le_div_of_nonneg_left (norm_nonneg _) hR w.property⟩
        have hz0 : z.val≠0 := div_ne_zero hq hw0
        refine Or.inr ⟨z,?_⟩
        change ellipticDiskMap c s R hc.1 hR (q 0) hq z=(p : OnePoint (Scaled c s))
        rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz0]
        have he : (⟨q 0/z.val,capDisk_inv_outer _ hq R hR z hz0⟩ : outerW R)=w := Subtype.ext (by dsimp [z]; field_simp [hq,hw0])
        rw [he,hw]
  exact ⟨(diskGlueHomeo f g i j hfc hgc hf hg hcross).trans ((Homeomorph.setCongr hall).trans (Homeomorph.Set.univ _))⟩
#print axioms ellipticCompactGlueHomeo
end ThomasYauInner
