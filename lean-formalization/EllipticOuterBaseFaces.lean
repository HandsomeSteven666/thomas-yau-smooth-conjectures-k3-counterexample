import EllipticOuterTriangle
open scoped Topology
noncomputable section
open Classical
open Set Metric Topology
namespace ThomasYauInner

def baryCoord (i : Fin 3) (p : ℝ × ℝ) : ℝ :=
  if i=0 then 1-p.1-p.2 else if i=1 then p.1 else p.2

def outerAffine (i : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ :=
  if i=0 then ((1+2*p.1-p.2)/3,(1-p.1+2*p.2)/3)
  else if i=1 then ((1-p.1-p.2)/3,(1-p.1+2*p.2)/3)
  else ((1-p.1+2*p.2)/3,(1-p.1-p.2)/3)

def outerAffineInv (i : Fin 3) (p : ℝ × ℝ) : ℝ × ℝ :=
  if i=0 then (2*p.1+p.2-1,p.1+2*p.2-1)
  else if i=1 then (1-2*p.1-p.2,p.2-p.1)
  else (1-p.1-2*p.2,p.1-p.2)

def outerAffineHomeo (i : Fin 3) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun := outerAffine i
  invFun := outerAffineInv i
  left_inv p := by fin_cases i <;> simp [outerAffine,outerAffineInv] <;> apply Prod.ext <;> simp <;> ring
  right_inv p := by fin_cases i <;> simp [outerAffine,outerAffineInv] <;> apply Prod.ext <;> simp <;> ring
  continuous_toFun := by
    change Continuous (fun p : ℝ × ℝ => outerAffine i p)
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> simp [outerAffine,h0,h1] <;> constructor <;> fun_prop
  continuous_invFun := by
    change Continuous (fun p : ℝ × ℝ => outerAffineInv i p)
    by_cases h0 : i=0 <;> by_cases h1 : i=1 <;> simp [outerAffineInv,h0,h1] <;> constructor <;> fun_prop

def outerBaryFace (i : Fin 3) : Set (ℝ × ℝ) :=
  {p | baryCoord i p≤0 ∧ ∀ j, baryCoord i p≤baryCoord j p}

theorem outerAffine_mem (i : Fin 3) (p : ℝ × ℝ) :
    p∈exteriorQuadrant ↔ outerAffine i p∈outerBaryFace i := by
  fin_cases i
  all_goals
    constructor
    · intro h
      obtain ⟨h1,h2,h3⟩ := h
      refine ⟨?_,fun j => ?_⟩
      · norm_num [outerAffine,outerBaryFace,baryCoord] <;> linarith
      · fin_cases j <;> norm_num [outerAffine,baryCoord] <;> linarith
    · intro h
      obtain ⟨h1,h2⟩ := h
      have h20 := h2 0
      have h21 := h2 1
      have h22 := h2 2
      norm_num [outerAffine,baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h1 h20 h21 h22
      exact ⟨by linarith,by linarith,by linarith⟩

theorem baryFaces_cover (p : ℝ × ℝ) :
    p∈triangleSimplex ∨ ∃ i, p∈outerBaryFace i := by
  let a := 1-p.1-p.2
  let b := p.1
  let d := p.2
  have ha : baryCoord 0 p=a := rfl
  have hb : baryCoord 1 p=b := by simp [baryCoord,b]
  have hd : baryCoord 2 p=d := by simp [baryCoord,d,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  by_cases h : p∈triangleSimplex
  · exact Or.inl h
  · have hneg : a≤0 ∨ b≤0 ∨ d≤0 := by
      by_contra! hn
      apply h
      dsimp [a,b,d] at hn
      exact ⟨hn.2.1.le,hn.2.2.le,by linarith [hn.1]⟩
    right
    by_cases h0 : a≤b
    · by_cases h1 : a≤d
      · refine ⟨0,?_⟩
        change baryCoord 0 p≤0 ∧ ∀ j, baryCoord 0 p≤baryCoord j p
        refine ⟨by rw [ha]; rcases hneg with hneg|hneg|hneg <;> linarith,fun j => ?_⟩
        fin_cases j <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> dsimp [a,b,d] at * <;> linarith
      · refine ⟨2,?_⟩
        change baryCoord 2 p≤0 ∧ ∀ j, baryCoord 2 p≤baryCoord j p
        refine ⟨by rw [hd]; rcases hneg with hneg|hneg|hneg <;> linarith,fun j => ?_⟩
        fin_cases j <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> dsimp [a,b,d] at * <;> linarith
    · by_cases h1 : b≤d
      · refine ⟨1,?_⟩
        change baryCoord 1 p≤0 ∧ ∀ j, baryCoord 1 p≤baryCoord j p
        refine ⟨by rw [hb]; rcases hneg with hneg|hneg|hneg <;> linarith,fun j => ?_⟩
        fin_cases j <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> dsimp [a,b,d] at * <;> linarith
      · refine ⟨2,?_⟩
        change baryCoord 2 p≤0 ∧ ∀ j, baryCoord 2 p≤baryCoord j p
        refine ⟨by rw [hd]; rcases hneg with hneg|hneg|hneg <;> linarith,fun j => ?_⟩
        fin_cases j <;> norm_num [baryCoord,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> dsimp [a,b,d] at * <;> linarith

def outerBaryCompact (i : Fin 3) : Set (OnePoint (ℝ × ℝ)) :=
  (↑) '' outerBaryFace i ∪ {OnePoint.infty}

def outerFaceHomeo (i : Fin 3) : triangleSimplex ≃ₜ outerBaryCompact i := by
  let H := (outerAffineHomeo i).onePointCongr
  have he (p : OnePoint (ℝ × ℝ)) : p∈exteriorTriangle ↔ H p∈outerBaryCompact i := by
    induction p using OnePoint.rec with
    | infty => simp [exteriorTriangle,outerBaryCompact,H,Homeomorph.onePointCongr]
    | coe p =>
      change ((p : OnePoint (ℝ × ℝ)) ∈ exteriorTriangle) ↔ ((outerAffine i p : ℝ × ℝ) : OnePoint (ℝ × ℝ))∈outerBaryCompact i
      simpa [exteriorTriangle,outerBaryCompact] using outerAffine_mem i p
  exact exteriorTriangleHomeo.trans (H.subtype he)

#print axioms outerFaceHomeo
#print axioms baryFaces_cover
end ThomasYauInner
