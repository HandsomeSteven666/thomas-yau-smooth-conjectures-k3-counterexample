import EllipticOuterBaseFaces
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def actualBaryHomeo (c s : ℝ) (hc : 0<c) (hs : s≠0) : (ℝ × ℝ) ≃ₜ ℂ where
  toFun := triangleParam c s
  invFun := triangleInverse c s
  left_inv p := by
    apply Prod.ext <;> simp [triangleInverse,triangleParam] <;> field_simp [hc.ne',hs] <;> ring
  right_inv x := by
    apply Complex.ext <;> simp [triangleInverse,triangleParam] <;> field_simp [hc.ne',hs] <;> ring
  continuous_toFun := by
    change Continuous (fun p : ℝ × ℝ => Complex.equivRealProdCLM.symm (c*s^2*(p.1+p.2-1),s^2*(p.1-p.2)))
    exact Complex.equivRealProdCLM.symm.continuous.comp (by fun_prop)
  continuous_invFun := by
    change Continuous (fun x : ℂ => triangleInverse c s x)
    unfold triangleInverse; fun_prop

def actualOuterFace (c s : ℝ) (i : Fin 3) : Set ℂ :=
  triangleParam c s '' outerBaryFace i
def actualOuterCompact (c s : ℝ) (i : Fin 3) : Set (OnePoint ℂ) :=
  (↑) '' actualOuterFace c s i ∪ {OnePoint.infty}
def actualInnerCompact (c s : ℝ) : Set (OnePoint ℂ) :=
  (↑) '' branchTriangle c s

theorem triangleParam_image (c s : ℝ) (hc : 0<c) (hs : s≠0) :
    triangleParam c s '' triangleSimplex=branchTriangle c s := by
  ext x
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact triangleParam_mem c s hc hs p hp
  · intro hx
    exact ⟨triangleInverse c s x,triangleInverse_mem c s hc hs x hx,(actualBaryHomeo c s hc hs).apply_symm_apply x⟩

def actualOuterFaceHomeo (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    triangleSimplex ≃ₜ actualOuterCompact c s i := by
  let H := (actualBaryHomeo c s hc hs).onePointCongr
  have he (p : OnePoint (ℝ × ℝ)) : p∈outerBaryCompact i ↔ H p∈actualOuterCompact c s i := by
    induction p using OnePoint.rec with
    | infty => simp [outerBaryCompact,actualOuterCompact,H,Homeomorph.onePointCongr]
    | coe p =>
      have hh : triangleParam c s p∈actualOuterFace c s i ↔ p∈outerBaryFace i := by
        constructor
        · rintro ⟨q,hq,hqp⟩
          exact (show p=q from (actualBaryHomeo c s hc hs).injective hqp.symm) ▸ hq
        · exact fun hp => ⟨p,hp,rfl⟩
      change (p : OnePoint (ℝ × ℝ))∈outerBaryCompact i ↔
        (triangleParam c s p : OnePoint ℂ)∈actualOuterCompact c s i
      simpa [outerBaryCompact,actualOuterCompact] using hh.symm
  exact (outerFaceHomeo i).trans (H.subtype he)

theorem actualBaseFaces_cover (c s : ℝ) (hc : 0<c) (hs : s≠0) :
    actualInnerCompact c s ∪ (⋃ i : Fin 3, actualOuterCompact c s i)=univ := by
  apply eq_univ_iff_forall.mpr
  intro p
  induction p using OnePoint.rec with
  | infty => exact Or.inr (mem_iUnion.mpr ⟨0,Or.inr rfl⟩)
  | coe p =>
    let H := actualBaryHomeo c s hc hs
    let q := H.symm p
    have hh : triangleParam c s q=p := H.apply_symm_apply p
    rcases baryFaces_cover q with h|⟨i,hi⟩
    · exact Or.inl ⟨p,hh ▸ triangleParam_mem c s hc hs q h,rfl⟩
    · exact Or.inr (mem_iUnion.mpr ⟨i,Or.inl ⟨p,⟨q,hi,hh⟩,rfl⟩⟩)

#print axioms actualOuterFaceHomeo
#print axioms actualBaseFaces_cover
end ThomasYauInner
