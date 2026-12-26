import EllipticPeriodicReverseBase
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner
set_option maxHeartbeats 3000000
theorem grid_collision_2_2 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine ((some 0),false) x).1-(gridAffine ((some 0),false) y).1=0 ∨
      (gridAffine ((some 0),false) x).1-(gridAffine ((some 0),false) y).1=2 ∨ (gridAffine ((some 0),false) x).1-(gridAffine ((some 0),false) y).1= -2)
    (h₂ : (gridAffine ((some 0),false) x).2-(gridAffine ((some 0),false) y).2=0 ∨
      (gridAffine ((some 0),false) x).2-(gridAffine ((some 0),false) y).2=2 ∨ (gridAffine ((some 0),false) x).2-(gridAffine ((some 0),false) y).2= -2) :
    canonicalFacePoint c s hc hs (some 0) false x=canonicalFacePoint c s hc hs (some 0) false y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · have hxy : x=y := by apply Subtype.ext; apply Prod.ext <;> linarith
    rw [hxy]
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_2_3 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine ((some 0),false) x).1-(gridAffine ((some 0),true) y).1=0 ∨
      (gridAffine ((some 0),false) x).1-(gridAffine ((some 0),true) y).1=2 ∨ (gridAffine ((some 0),false) x).1-(gridAffine ((some 0),true) y).1= -2)
    (h₂ : (gridAffine ((some 0),false) x).2-(gridAffine ((some 0),true) y).2=0 ∨
      (gridAffine ((some 0),false) x).2-(gridAffine ((some 0),true) y).2=2 ∨ (gridAffine ((some 0),false) x).2-(gridAffine ((some 0),true) y).2= -2) :
    canonicalFacePoint c s hc hs (some 0) false x=canonicalFacePoint c s hc hs (some 0) true y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · have hx : x=simplexCorner 2 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 2 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have hx : x=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
  · exfalso; linarith
  · have hx : x=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
theorem grid_collision_2_4 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine ((some 0),false) x).1-(gridAffine ((some 1),false) y).1=0 ∨
      (gridAffine ((some 0),false) x).1-(gridAffine ((some 1),false) y).1=2 ∨ (gridAffine ((some 0),false) x).1-(gridAffine ((some 1),false) y).1= -2)
    (h₂ : (gridAffine ((some 0),false) x).2-(gridAffine ((some 1),false) y).2=0 ∨
      (gridAffine ((some 0),false) x).2-(gridAffine ((some 1),false) y).2=2 ∨ (gridAffine ((some 0),false) x).2-(gridAffine ((some 1),false) y).2= -2) :
    canonicalFacePoint c s hc hs (some 0) false x=canonicalFacePoint c s hc hs (some 1) false y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · have hx : x=simplexCorner 2 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 2 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have hx : x=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
theorem grid_collision_2_5 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine ((some 0),false) x).1-(gridAffine ((some 1),true) y).1=0 ∨
      (gridAffine ((some 0),false) x).1-(gridAffine ((some 1),true) y).1=2 ∨ (gridAffine ((some 0),false) x).1-(gridAffine ((some 1),true) y).1= -2)
    (h₂ : (gridAffine ((some 0),false) x).2-(gridAffine ((some 1),true) y).2=0 ∨
      (gridAffine ((some 0),false) x).2-(gridAffine ((some 1),true) y).2=2 ∨ (gridAffine ((some 0),false) x).2-(gridAffine ((some 1),true) y).2= -2) :
    canonicalFacePoint c s hc hs (some 0) false x=canonicalFacePoint c s hc hs (some 1) true y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · let t : unitInterval := ⟨x.val.1+x.val.2,⟨add_nonneg x1 x2,x3⟩⟩
    have hx : x=raySimplexInput 0 2 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [raySimplexInput,outerEdgeLeft,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=raySimplexInput 1 2 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [raySimplexInput,outerEdgeLeft,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy]
    exact canonical_outer_outer_seam c s hc hs 2 false t
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_2_6 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine ((some 0),false) x).1-(gridAffine ((some 2),false) y).1=0 ∨
      (gridAffine ((some 0),false) x).1-(gridAffine ((some 2),false) y).1=2 ∨ (gridAffine ((some 0),false) x).1-(gridAffine ((some 2),false) y).1= -2)
    (h₂ : (gridAffine ((some 0),false) x).2-(gridAffine ((some 2),false) y).2=0 ∨
      (gridAffine ((some 0),false) x).2-(gridAffine ((some 2),false) y).2=2 ∨ (gridAffine ((some 0),false) x).2-(gridAffine ((some 2),false) y).2= -2) :
    canonicalFacePoint c s hc hs (some 0) false x=canonicalFacePoint c s hc hs (some 2) false y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · have hx : x=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 2 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
  · exfalso; linarith
  · have hx : x=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_2_7 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine ((some 0),false) x).1-(gridAffine ((some 2),true) y).1=0 ∨
      (gridAffine ((some 0),false) x).1-(gridAffine ((some 2),true) y).1=2 ∨ (gridAffine ((some 0),false) x).1-(gridAffine ((some 2),true) y).1= -2)
    (h₂ : (gridAffine ((some 0),false) x).2-(gridAffine ((some 2),true) y).2=0 ∨
      (gridAffine ((some 0),false) x).2-(gridAffine ((some 2),true) y).2=2 ∨ (gridAffine ((some 0),false) x).2-(gridAffine ((some 2),true) y).2= -2) :
    canonicalFacePoint c s hc hs (some 0) false x=canonicalFacePoint c s hc hs (some 2) true y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · let t : unitInterval := ⟨x.val.1+x.val.2,⟨add_nonneg x1 x2,x3⟩⟩
    have hx : x=raySimplexInput 0 1 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [raySimplexInput,outerEdgeLeft,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=raySimplexInput 2 1 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [raySimplexInput,outerEdgeLeft,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy]
    exact canonical_outer_outer_seam c s hc hs 1 false t
  · exfalso; linarith
  · exfalso; linarith
end ThomasYauInner
