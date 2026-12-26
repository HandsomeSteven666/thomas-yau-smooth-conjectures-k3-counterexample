import EllipticCanonicalQuotient
import Mathlib.Topology.Instances.AddCircle
open scoped Topology
open Set Topology
noncomputable section
namespace ThomasYauInner

abbrev PeriodicTorus := AddCircle (2:ℝ) × AddCircle (2:ℝ)

def periodicVertexCoord (v : Fin 4) : ℝ × ℝ :=
  match v.val with | 0 => (0,0) | 1 => (1,0) | 2 => (0,1) | _ => (1,1)

def gridCorners (a : Option (Fin 3)) (b : Bool) : (ℝ×ℝ) × (ℝ×ℝ) × (ℝ×ℝ) :=
  match a with
  | none => if b then ((1,0),(2,1),(1,1)) else ((1,2),(0,1),(1,1))
  | some i =>
    if i=0 then (if b then ((2,2),(2,1),(1,1)) else ((0,0),(0,1),(1,1)))
    else if i=1 then (if b then ((0,0),(1,0),(1,1)) else ((2,2),(1,2),(1,1)))
    else (if b then ((2,0),(1,0),(2,1)) else ((0,2),(1,2),(0,1)))

def gridAffine (f : FaceLabel) (x : triangleSimplex) : ℝ×ℝ :=
  let (p,q,r) := gridCorners f.1 f.2
  (p.1+x.val.1*(q.1-p.1)+x.val.2*(r.1-p.1),
   p.2+x.val.1*(q.2-p.2)+x.val.2*(r.2-p.2))

def periodicPair (p : ℝ×ℝ) : PeriodicTorus := (p.1,p.2)

def periodicGridPoint (f : FaceLabel) (x : triangleSimplex) : PeriodicTorus := periodicPair (gridAffine f x)

theorem gridAffine_cont (f : FaceLabel) : Continuous (gridAffine f) := by
  unfold gridAffine
  generalize gridCorners f.1 f.2=p
  obtain ⟨u,v,w⟩ := p
  exact ((continuous_const.add ((continuous_fst.comp continuous_subtype_val).mul continuous_const)).add
    ((continuous_snd.comp continuous_subtype_val).mul continuous_const)).prodMk
    ((continuous_const.add ((continuous_fst.comp continuous_subtype_val).mul continuous_const)).add
      ((continuous_snd.comp continuous_subtype_val).mul continuous_const))

theorem periodicGridPoint_cont (f : FaceLabel) : Continuous (periodicGridPoint f) := by
  have hp : Continuous periodicPair := (QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk
    (QuotientAddGroup.continuous_mk.comp continuous_snd)
  exact hp.comp (gridAffine_cont f)

theorem periodic_coord_shift (x y : ℝ) (h : x-y=0 ∨ x-y=2 ∨ x-y= -2) :
    (x : AddCircle (2:ℝ))=(y : AddCircle (2:ℝ)) := by
  rcases h with h|h|h
  · rw [sub_eq_zero.mp h]
  · rw [show x=y+2 by linarith]
    exact AddCircle.coe_add_period 2 y
  · rw [show y=x+2 by linarith]
    exact (AddCircle.coe_add_period 2 x).symm

theorem periodicGrid_corner (a : Option (Fin 3)) (b : Bool) (j : Fin 3) :
    periodicGridPoint (a,b) (simplexCorner j)=periodicPair (periodicVertexCoord (canonicalCornerLabel a j)) := by
  cases a with
  | none =>
    cases b <;> fin_cases j <;>
    apply Prod.ext <;> apply periodic_coord_shift <;>
    norm_num [Fin.val_succ,periodicGridPoint,periodicPair,gridAffine,gridCorners,simplexCorner,canonicalCornerLabel,
      periodicVertexCoord,outerEdgeLeft,outerEdgeRight,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (⟨2,by decide⟩:Fin 3)=2 by decide,
      show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,
      show Fin.succ (0:Fin 3)=(1:Fin 4) by decide,
      show Fin.succ (1:Fin 3)=(2:Fin 4) by decide,
      show Fin.succ (2:Fin 3)=(3:Fin 4) by decide]
  | some i =>
    fin_cases i <;> cases b <;> fin_cases j <;>
    apply Prod.ext <;> apply periodic_coord_shift <;>
    norm_num [Fin.val_succ,periodicGridPoint,periodicPair,gridAffine,gridCorners,simplexCorner,canonicalCornerLabel,
      periodicVertexCoord,outerEdgeLeft,outerEdgeRight,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,show (⟨2,by decide⟩:Fin 3)=2 by decide,
      show (2:Fin 4)≠0 by decide,show (2:Fin 4)≠1 by decide,
      show (3:Fin 4)≠0 by decide,show (3:Fin 4)≠1 by decide,show (3:Fin 4)≠2 by decide,
      show Fin.succ (0:Fin 3)=(1:Fin 4) by decide,
      show Fin.succ (1:Fin 3)=(2:Fin 4) by decide,
      show Fin.succ (2:Fin 3)=(3:Fin 4) by decide]

theorem periodicGrid_inner_seam (i : Fin 3) (b : Bool) (t : unitInterval) :
    periodicGridPoint (some i,b) (simplexEdgeInput 0 t)=
      periodicGridPoint (none,b) (simplexEdgeInput i (diagonalBaseParam i t)) := by
  fin_cases i <;> cases b <;> apply Prod.ext <;> apply periodic_coord_shift <;>
    norm_num [Fin.ext_iff,Fin.val_succ,periodicGridPoint,periodicPair,gridAffine,gridCorners,simplexEdgeInput,innerEdgeParam,
      diagonalBaseParam,flippedInterval,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] <;>
    (left; ring)

theorem periodicGrid_outer_seam (k : Fin 3) (b : Bool) (t : unitInterval) :
    periodicGridPoint (some (outerEdgeLeft k),b) (raySimplexInput (outerEdgeLeft k) k t)=
      periodicGridPoint (some (outerEdgeRight k),!b) (raySimplexInput (outerEdgeRight k) k t) := by
  fin_cases k <;> cases b <;> apply Prod.ext <;> apply periodic_coord_shift <;>
    norm_num [Fin.ext_iff,Fin.val_succ,periodicGridPoint,periodicPair,gridAffine,gridCorners,raySimplexInput,outerEdgeLeft,outerEdgeRight,
      show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem periodicGrid_compatible : CanonicalCompatible periodicGridPoint :=
  ⟨fun a a' b b' j j' h => by rw [periodicGrid_corner,periodicGrid_corner,h],periodicGrid_inner_seam,periodicGrid_outer_seam⟩

#print axioms periodicGrid_compatible
end ThomasYauInner
