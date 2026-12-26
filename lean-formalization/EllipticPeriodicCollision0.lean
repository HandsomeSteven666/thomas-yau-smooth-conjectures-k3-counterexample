import EllipticPeriodicReverseBase
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner
set_option maxHeartbeats 3000000
theorem grid_collision_0_0 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine (none,false) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine (none,false) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine (none,false) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine (none,false) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine (none,false) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine (none,false) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs none false y := by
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
theorem grid_collision_0_1 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine (none,true) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine (none,true) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine (none,true) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine (none,true) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine (none,true) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine (none,true) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs none true y := by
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
  · have hx : x=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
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
  · exfalso; linarith
theorem grid_collision_0_2 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine ((some 0),false) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine ((some 0),false) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine ((some 0),false) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine ((some 0),false) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine ((some 0),false) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine ((some 0),false) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs (some 0) false y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · let t : unitInterval := ⟨y.val.1,⟨y1,by linarith⟩⟩
    have hx : x=simplexEdgeInput 0 (diagonalBaseParam 0 t) := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexEdgeInput,innerEdgeParam,diagonalBaseParam,flippedInterval,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexEdgeInput 0 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexEdgeInput,innerEdgeParam,t]; all_goals linarith
    rw [hx,hy]
    exact (canonical_inner_outer_seam c s hc hs 0 false t).symm
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_0_3 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine ((some 0),true) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine ((some 0),true) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine ((some 0),true) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine ((some 0),true) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine ((some 0),true) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine ((some 0),true) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs (some 0) true y := by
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
  · have hx : x=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_0_4 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine ((some 1),false) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine ((some 1),false) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine ((some 1),false) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine ((some 1),false) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine ((some 1),false) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine ((some 1),false) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs (some 1) false y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · let t : unitInterval := ⟨y.val.1,⟨y1,by linarith⟩⟩
    have hx : x=simplexEdgeInput 1 (diagonalBaseParam 1 t) := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexEdgeInput,innerEdgeParam,diagonalBaseParam,flippedInterval,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexEdgeInput 0 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexEdgeInput,innerEdgeParam,t]; all_goals linarith
    rw [hx,hy]
    exact (canonical_inner_outer_seam c s hc hs 1 false t).symm
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_0_5 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine ((some 1),true) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine ((some 1),true) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine ((some 1),true) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine ((some 1),true) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine ((some 1),true) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine ((some 1),true) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs (some 1) true y := by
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
  · have hx : x=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 1 := by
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
theorem grid_collision_0_6 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine ((some 2),false) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine ((some 2),false) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine ((some 2),false) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine ((some 2),false) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine ((some 2),false) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine ((some 2),false) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs (some 2) false y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · let t : unitInterval := ⟨y.val.1,⟨y1,by linarith⟩⟩
    have hx : x=simplexEdgeInput 2 (diagonalBaseParam 2 t) := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexEdgeInput,innerEdgeParam,diagonalBaseParam,flippedInterval,t,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexEdgeInput 0 t := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexEdgeInput,innerEdgeParam,t]; all_goals linarith
    rw [hx,hy]
    exact (canonical_inner_outer_seam c s hc hs 2 false t).symm
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
theorem grid_collision_0_7 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (x y : triangleSimplex)
    (h₁ : (gridAffine (none,false) x).1-(gridAffine ((some 2),true) y).1=0 ∨
      (gridAffine (none,false) x).1-(gridAffine ((some 2),true) y).1=2 ∨ (gridAffine (none,false) x).1-(gridAffine ((some 2),true) y).1= -2)
    (h₂ : (gridAffine (none,false) x).2-(gridAffine ((some 2),true) y).2=0 ∨
      (gridAffine (none,false) x).2-(gridAffine ((some 2),true) y).2=2 ∨ (gridAffine (none,false) x).2-(gridAffine ((some 2),true) y).2= -2) :
    canonicalFacePoint c s hc hs none false x=canonicalFacePoint c s hc hs (some 2) true y := by
  have x1 := x.property.1
  have x2 := x.property.2.1
  have x3 := x.property.2.2
  have y1 := y.property.1
  have y2 := y.property.2.1
  have y3 := y.property.2.2
  norm_num [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at h₁ h₂
  rcases h₁ with h₁|h₁|h₁ <;> rcases h₂ with h₂|h₂|h₂
  · exfalso; linarith
  · have hx : x=simplexCorner 0 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · exfalso; linarith
  · have hx : x=simplexCorner 1 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    have hy : y=simplexCorner 2 := by
      apply Subtype.ext; apply Prod.ext <;>
        norm_num [simplexCorner,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;> linarith
    rw [hx,hy,canonical_corner_vertex,canonical_corner_vertex]
    all_goals exact congrArg (actualVertexPoint c s) (by decide)
  · exfalso; linarith
  · exfalso; linarith
end ThomasYauInner
