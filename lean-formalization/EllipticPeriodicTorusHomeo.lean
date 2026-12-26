import EllipticPeriodicCollision0
import EllipticPeriodicCollision1
import EllipticPeriodicCollision2
import EllipticPeriodicCollision3
import EllipticPeriodicCollision4
import EllipticPeriodicCollision5
import EllipticPeriodicCollision6
import EllipticPeriodicCollision7
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner
set_option maxHeartbeats 3000000
theorem periodic_grid_reverse (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f g : FaceLabel)
    (x y : triangleSimplex) (h : periodicGridPoint f x=periodicGridPoint g y) :
    canonicalFacePoint c s hc hs f.1 f.2 x=canonicalFacePoint c s hc hs g.1 g.2 y := by
  have hx := gridAffine_mem f x
  have hy := gridAffine_mem g y
  have h1 := periodic_coord_reverse _ _ hx.1 hy.1 (congrArg Prod.fst h)
  have h2 := periodic_coord_reverse _ _ hx.2 hy.2 (congrArg Prod.snd h)
  have h1' := periodic_coord_reverse _ _ hy.1 hx.1 (congrArg Prod.fst h.symm)
  have h2' := periodic_coord_reverse _ _ hy.2 hx.2 (congrArg Prod.snd h.symm)
  obtain ⟨a,b⟩ := f
  obtain ⟨a',b'⟩ := g
  rcases a with _ | i <;> rcases a' with _ | j <;> cases b <;> cases b'
  all_goals try fin_cases i
  all_goals try fin_cases j
  all_goals first
    | exact grid_collision_0_0 c s hc hs x y h1 h2
    | exact grid_collision_0_1 c s hc hs x y h1 h2
    | exact (grid_collision_0_1 c s hc hs y x h1' h2').symm
    | exact grid_collision_0_2 c s hc hs x y h1 h2
    | exact (grid_collision_0_2 c s hc hs y x h1' h2').symm
    | exact grid_collision_0_3 c s hc hs x y h1 h2
    | exact (grid_collision_0_3 c s hc hs y x h1' h2').symm
    | exact grid_collision_0_4 c s hc hs x y h1 h2
    | exact (grid_collision_0_4 c s hc hs y x h1' h2').symm
    | exact grid_collision_0_5 c s hc hs x y h1 h2
    | exact (grid_collision_0_5 c s hc hs y x h1' h2').symm
    | exact grid_collision_0_6 c s hc hs x y h1 h2
    | exact (grid_collision_0_6 c s hc hs y x h1' h2').symm
    | exact grid_collision_0_7 c s hc hs x y h1 h2
    | exact (grid_collision_0_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_1_1 c s hc hs x y h1 h2
    | exact grid_collision_1_2 c s hc hs x y h1 h2
    | exact (grid_collision_1_2 c s hc hs y x h1' h2').symm
    | exact grid_collision_1_3 c s hc hs x y h1 h2
    | exact (grid_collision_1_3 c s hc hs y x h1' h2').symm
    | exact grid_collision_1_4 c s hc hs x y h1 h2
    | exact (grid_collision_1_4 c s hc hs y x h1' h2').symm
    | exact grid_collision_1_5 c s hc hs x y h1 h2
    | exact (grid_collision_1_5 c s hc hs y x h1' h2').symm
    | exact grid_collision_1_6 c s hc hs x y h1 h2
    | exact (grid_collision_1_6 c s hc hs y x h1' h2').symm
    | exact grid_collision_1_7 c s hc hs x y h1 h2
    | exact (grid_collision_1_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_2_2 c s hc hs x y h1 h2
    | exact grid_collision_2_3 c s hc hs x y h1 h2
    | exact (grid_collision_2_3 c s hc hs y x h1' h2').symm
    | exact grid_collision_2_4 c s hc hs x y h1 h2
    | exact (grid_collision_2_4 c s hc hs y x h1' h2').symm
    | exact grid_collision_2_5 c s hc hs x y h1 h2
    | exact (grid_collision_2_5 c s hc hs y x h1' h2').symm
    | exact grid_collision_2_6 c s hc hs x y h1 h2
    | exact (grid_collision_2_6 c s hc hs y x h1' h2').symm
    | exact grid_collision_2_7 c s hc hs x y h1 h2
    | exact (grid_collision_2_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_3_3 c s hc hs x y h1 h2
    | exact grid_collision_3_4 c s hc hs x y h1 h2
    | exact (grid_collision_3_4 c s hc hs y x h1' h2').symm
    | exact grid_collision_3_5 c s hc hs x y h1 h2
    | exact (grid_collision_3_5 c s hc hs y x h1' h2').symm
    | exact grid_collision_3_6 c s hc hs x y h1 h2
    | exact (grid_collision_3_6 c s hc hs y x h1' h2').symm
    | exact grid_collision_3_7 c s hc hs x y h1 h2
    | exact (grid_collision_3_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_4_4 c s hc hs x y h1 h2
    | exact grid_collision_4_5 c s hc hs x y h1 h2
    | exact (grid_collision_4_5 c s hc hs y x h1' h2').symm
    | exact grid_collision_4_6 c s hc hs x y h1 h2
    | exact (grid_collision_4_6 c s hc hs y x h1' h2').symm
    | exact grid_collision_4_7 c s hc hs x y h1 h2
    | exact (grid_collision_4_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_5_5 c s hc hs x y h1 h2
    | exact grid_collision_5_6 c s hc hs x y h1 h2
    | exact (grid_collision_5_6 c s hc hs y x h1' h2').symm
    | exact grid_collision_5_7 c s hc hs x y h1 h2
    | exact (grid_collision_5_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_6_6 c s hc hs x y h1 h2
    | exact grid_collision_6_7 c s hc hs x y h1 h2
    | exact (grid_collision_6_7 c s hc hs y x h1' h2').symm
    | exact grid_collision_7_7 c s hc hs x y h1 h2
theorem referenceToPeriodicTorus_inj : Function.Injective referenceToPeriodicTorus := by
  intro a b
  induction a using Quotient.inductionOn with | _ x =>
  induction b using Quotient.inductionOn with | _ y =>
  intro h
  apply Quotient.sound
  obtain ⟨f,x⟩ := x
  obtain ⟨g,y⟩ := y
  exact periodic_grid_reverse (1/2) 1 (by norm_num) one_ne_zero f g x y h

def referencePeriodicTorusHomeo : ReferenceSurface ≃ₜ PeriodicTorus := by
  haveI : CompactSpace triangleSimplex := isCompact_iff_compactSpace.mp triangleSimplex_compact
  exact (referenceToPeriodicTorus_cont.isClosedEmbedding referenceToPeriodicTorus_inj).isEmbedding.toHomeomorphOfSurjective
    referenceToPeriodicTorus_surj

def actualPeriodicTorusHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    OnePoint (Scaled c s) ≃ₜ AddCircle (2:ℝ) × AddCircle (2:ℝ) :=
  (referenceSurfaceHomeo c s hc hs).symm.trans referencePeriodicTorusHomeo

#print axioms periodic_grid_reverse
#print axioms referenceToPeriodicTorus_inj
#print axioms actualPeriodicTorusHomeo
end ThomasYauInner
