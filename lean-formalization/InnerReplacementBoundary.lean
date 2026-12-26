import K3CapSeamParam
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart ThomasYauGlue
namespace ThomasYauInner

theorem replacementHomeo_on_annulus (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hR : r≤R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val))
    (w : fixedAnnulus r R) :
    ∀ (hp : scaledGraph c s w.val∈innerPiece c s R),
    (actualReplacementHomeo c s r R a b hc hs hG hr hR hss hab hra hsub hEmb ⟨scaledGraph c s w.val,hp⟩).val =
      normalizedGraph c s r R a b hc.1 hs G w.val := by
  intro hp
  unfold actualReplacementHomeo
  change (gluedMap (innerPiece c s r) (scaledAnnulus c s r R) _
    (annulusChangeHomeo c s r R a b hc.1 hs G hsub hEmb) _).val=_
  rw [gluedMap_on_B _ _ _ _ (fun p h => annulusChange_fix c s r R a b hc.1 hs hG hab hra hsub hEmb p (Or.inl h.1))
    _ (show scaledGraph c s w.val∈scaledAnnulus c s r R from ⟨w.val,w.property,rfl⟩)]
  exact annulusChange_on_graph c s r R a b hc.1 hs G hsub hEmb w

theorem replacementHomeo_on_boundary (c s r R a b : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    {G : Curve c→ℝ} (hG : ActualRealExact c G) (hr : 0<r) (hrR : r<R) (hss : s^2≤r^2/4)
    (hab : a<b) (hra : r^2<a) (hbR : b<R^2) (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc.1 hs G w.val))
    (w : ℂ) (hw : w∈Metric.sphere 0 R)
    (hp : scaledGraph c s w∈innerPiece c s R) :
    (actualReplacementHomeo c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb ⟨scaledGraph c s w,hp⟩).val =
      cuspParam w := by
  have hn : ‖w‖=R := by simpa [Metric.mem_sphere,dist_zero_right] using hw
  have hwa : w∈fixedAnnulus r R := ⟨by rw [hn]; exact hrR.le,hn.le⟩
  rw [replacementHomeo_on_annulus c s r R a b hc hs hG hr hrR.le hss hab hra hsub hEmb ⟨w,hwa⟩ hp]
  exact Prod.ext rfl (normalizedCutoff_outer c s r R a b hc.1 hs G hab w (hsub hwa)
    (by rw [normSq_square_norm,norm_pow,hn]; exact hbR))
#print axioms replacementHomeo_on_annulus
#print axioms replacementHomeo_on_boundary
end ThomasYauInner
