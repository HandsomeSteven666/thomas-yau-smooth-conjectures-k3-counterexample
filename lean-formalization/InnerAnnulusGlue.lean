import CompactGlueHomeo
import InnerBranches
import K3ReplacementCompact
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart
namespace ThomasYauInner

def scaledGraph (c s : ℝ) (w : ℂ) : ℂ × ℂ := (w^2,annulusY c s w)
def scaledAnnulus (c s r R : ℝ) : Set (ℂ × ℂ) := scaledGraph c s '' fixedAnnulus r R

theorem scaledGraph_inj (c s r R : ℝ) (hsub : fixedAnnulus r R⊆annulusGood c s) :
    InjOn (scaledGraph c s) (fixedAnnulus r R) := by
  intro u hu v hv he
  have hx : u^2=v^2 := congrArg Prod.fst he
  have hy : annulusY c s u=annulusY c s v := congrArg Prod.snd he
  have h : (u-v)*(u+v)=0 := by linear_combination hx
  rcases mul_eq_zero.mp h with h|h
  · exact sub_eq_zero.mp h
  · have hv' : v= -u := by linear_combination h
    rw [hv',annulusY_neg] at hy
    exact False.elim ((annulusY_ne_zero c s u (hsub hu)) (by linear_combination hy/2))

def graphImageHomeo (f : ℂ→ℂ × ℂ) (r R : ℝ)
    (h : IsClosedEmbedding (fun w : fixedAnnulus r R => f w.val)) :
    fixedAnnulus r R ≃ₜ (f '' fixedAnnulus r R : Set (ℂ × ℂ)) := by
  let g : fixedAnnulus r R→(f '' fixedAnnulus r R : Set (ℂ × ℂ)) :=
    fun w => ⟨f w.val,⟨w.val,w.property,rfl⟩⟩
  have hg : Continuous g := h.continuous.subtype_mk _
  have hi : Function.Injective g := fun x y hxy => h.injective (congrArg Subtype.val hxy)
  have hsur : Function.Surjective g := by
    intro x
    obtain ⟨w,hw,he⟩ := x.property
    exact ⟨⟨w,hw⟩,Subtype.ext he⟩
  haveI : CompactSpace (fixedAnnulus r R) := isCompact_iff_compactSpace.mp (fixedAnnulus_compact r R)
  exact (hg.isClosedEmbedding hi).isEmbedding.toHomeomorphOfSurjective hsur

theorem graphImageHomeo_apply (f : ℂ→ℂ × ℂ) (r R : ℝ)
    (h : IsClosedEmbedding (fun w : fixedAnnulus r R => f w.val)) (w : fixedAnnulus r R) :
    (graphImageHomeo f r R h w).val=f w.val := rfl

theorem scaledGraph_closedEmbedding (c s r R : ℝ) (hsub : fixedAnnulus r R⊆annulusGood c s) :
    IsClosedEmbedding (fun w : fixedAnnulus r R => scaledGraph c s w.val) := by
  haveI : CompactSpace (fixedAnnulus r R) := isCompact_iff_compactSpace.mp (fixedAnnulus_compact r R)
  apply Continuous.isClosedEmbedding
  · exact continuousOn_iff_continuous_restrict.mp ((continuousOn_id.pow 2).prodMk
      ((annulusY_smooth c s).continuousOn.mono hsub))
  · intro u v he; exact Subtype.ext (scaledGraph_inj c s r R hsub u.property v.property he)

def annulusChangeHomeo (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc hs G w.val)) :
    (scaledAnnulus c s r R) ≃ₜ (normalizedGraph c s r R a b hc hs G '' fixedAnnulus r R : Set (ℂ × ℂ)) :=
  (graphImageHomeo (scaledGraph c s) r R (scaledGraph_closedEmbedding c s r R hsub)).symm.trans
    (graphImageHomeo (normalizedGraph c s r R a b hc hs G) r R hEmb)

theorem annulusChange_on_graph (c s r R a b : ℝ) (hc : 0<c) (hs : s≠0) (G : Curve c→ℝ)
    (hsub : fixedAnnulus r R⊆annulusGood c s)
    (hEmb : IsClosedEmbedding (fun w : fixedAnnulus r R => normalizedGraph c s r R a b hc hs G w.val))
    (w : fixedAnnulus r R) :
    (annulusChangeHomeo c s r R a b hc hs G hsub hEmb ⟨scaledGraph c s w.val,⟨w.val,w.property,rfl⟩⟩).val =
      normalizedGraph c s r R a b hc hs G w.val := by
  unfold annulusChangeHomeo
  change (graphImageHomeo _ _ _ hEmb ((graphImageHomeo (scaledGraph c s) r R
    (scaledGraph_closedEmbedding c s r R hsub)).symm _)).val=_
  rw [show (⟨scaledGraph c s w.val,⟨w.val,w.property,rfl⟩⟩ : scaledAnnulus c s r R)=
    graphImageHomeo (scaledGraph c s) r R (scaledGraph_closedEmbedding c s r R hsub) w from Subtype.ext rfl,
    Homeomorph.symm_apply_apply]
  rfl

theorem innerAnnulus_union (c s r R : ℝ) (hr : 0≤r) (hR : r≤R) (hsub : fixedAnnulus r R⊆annulusGood c s) :
    innerPiece c s R=innerPiece c s r ∪ scaledAnnulus c s r R := by
  ext p
  constructor
  · intro hp
    by_cases h : ‖p.1‖≤r^2
    · exact Or.inl ⟨h,hp.2⟩
    · let w := root p.1
      have hx : w^2=p.1 := root_sq _
      have hw := square_norm_mem r R hr (hr.trans hR) w p.1 hx (le_of_not_ge h) hp.1
      have hy : p.2^2=(w^2+(c:ℂ)*(s:ℂ)^2)*(w^4+(s:ℂ)^4) := by
        rw [show w^4=(w^2)^2 by ring,hx]; exact hp.2
      rcases scaled_fibre_two_sheets c s w p.2 (hsub hw) hy with hh|hh
      · exact Or.inr ⟨w,hw,Prod.ext hx hh.symm⟩
      · have hw' : -w∈fixedAnnulus r R := by simpa [fixedAnnulus,norm_neg] using hw
        have hx' : (-w)^2=p.1 := by rw [neg_pow,show (-1:ℂ)^2=1 by norm_num,one_mul,hx]
        exact Or.inr ⟨-w,hw',Prod.ext hx' hh.symm⟩
  · rintro (hp|⟨w,hw,rfl⟩)
    · exact ⟨hp.1.trans (by gcongr),hp.2⟩
    · refine ⟨?_ ,?_⟩
      · change ‖w^2‖≤R^2; rw [norm_pow]; gcongr; exact hw.2
      · change annulusY c s w^2=(w^2+(c:ℂ)*(s:ℂ)^2)*((w^2)^2+(s:ℂ)^4)
        rw [annulusY_actual_sq c s w (hsub hw).1]; ring
#print axioms graphImageHomeo
#print axioms innerAnnulus_union
end ThomasYauInner
