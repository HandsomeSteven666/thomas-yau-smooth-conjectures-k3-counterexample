import K3JointAnnularEmbedding
import K3CompactHamiltonianExtension
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

-- Neighborhood extension of an actual annular image value, using the
-- inverse branch of the closed embedded joint family.
theorem jointAnnularLocalPatch (c r R a b l u : ℝ) (hc : 0<c)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hl : 0<l) (hr : 0<r) (hrR : r≤R)
    (hsub : ∀ s∈Icc l u, fixedAnnulus r R⊆annulusGood c s)
    (hemb : ∀ s (hs : s∈Icc l u), Function.Injective
      (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc (hl.trans_le hs.1).ne' G w.val))
    (p : Icc l u ×ˢ fixedAnnulus r R) :
    ∃ U∈𝓝 (jointNormalizedGraph c r R a b hc G p.val),
      ContDiffOn ℝ ∞ (jointAnnulusHam c R a b hc G p.val.2) U ∧
      ∀ q : Icc l u ×ˢ fixedAnnulus r R,
        jointNormalizedGraph c r R a b hc G q.val∈U →
        jointAnnulusHam c R a b hc G p.val.2 (jointNormalizedGraph c r R a b hc G q.val)=
          -jointFlux c R a b hc G q.val := by
  let w := p.val.2
  let f : (Icc l u ×ˢ fixedAnnulus r R)→ℝ × P := fun q=>jointNormalizedGraph c r R a b hc G q.val
  have hf := jointAnnularEmbedding c r R a b l u hc hG hl hr hrR hsub hemb
  have hw : w≠0 := (hsub p.val.1 p.property.1 p.property.2).1
  have hlocal := localAnnulusRoot_inverse_eventually w hw
  obtain ⟨V,hV,hVo,hwV⟩ := _root_.mem_nhds_iff.mp hlocal
  let W : Set (Icc l u ×ˢ fixedAnnulus r R) := (fun q=>q.val.2) ⁻¹' V
  have hW : IsOpen W := hVo.preimage (continuous_snd.comp continuous_subtype_val)
  let B : Set (ℝ × P) := (f '' Wᶜ)ᶜ
  have hB : IsOpen B := (hf.isClosedMap _ hW.isClosed_compl).isOpen_compl
  have hpB : f p∈B := by
    intro h
    obtain ⟨q,hq,he⟩ := h
    exact hq (show q∈W by rw [hf.injective he]; exact hwV)
  let D := jointAnnulusHamDomain c R w
  have hpD : f p∈D := by
    change w^2∈localAnnulusRootDomain w ∧
      (p.val.1,localAnnulusRoot w (w^2))∈annulusJointDomain c R
    rw [(localAnnulusRoot_center w hw).2]
    exact ⟨(localAnnulusRoot_center w hw).1,(hl.trans_le p.property.1.1).ne',
      hsub p.val.1 p.property.1 p.property.2,
      hsub p.val.1 p.property.1 ⟨by simpa [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)] using hrR,
        by simp [Complex.norm_real,abs_of_nonneg (hr.le.trans hrR)]⟩⟩
  refine ⟨B∩D,(hB.inter (jointAnnulusHamDomain_open c R w)).mem_nhds ⟨hpB,hpD⟩,
    (jointAnnulusHam_smooth c R a b hc hG w).mono inter_subset_right,?_⟩
  intro q hq
  have hqW : q∈W := by
    by_contra h
    exact hq.1 ⟨q,h,rfl⟩
  have hroot : localAnnulusRoot w (q.val.2^2)=q.val.2 := hV hqW
  change -jointFlux c R a b hc G (q.val.1,localAnnulusRoot w (q.val.2^2))=
    -jointFlux c R a b hc G q.val
  rw [hroot]

#print axioms jointAnnularLocalPatch
end ThomasYauPrimitive
