import EllipticTorusChordAnchor
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

abbrev PeriodCircle := AddCircle (2:ℝ)
def torusChordModel (up : Bool) (u : PeriodCircle) : PeriodicTorus :=
  (if up then (1:ℝ)+u else (1:ℝ),u)

theorem periodic_grid_chord_point (up b : Bool) (t : unitInterval) :
    periodicGridPoint (none,b) (simplexEdgeInput (if up then 2 else 1) t)=
    torusChordModel up (if b then (t.val:PeriodCircle) else ((-t.val:ℝ):PeriodCircle)) := by
  cases up <;> cases b <;> apply Prod.ext <;>
    norm_num [periodicGridPoint,periodicPair,gridAffine,gridCorners,simplexEdgeInput,innerEdgeParam,
      torusChordModel,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]

theorem periodCircle_half_cover (u : PeriodCircle) :
    ∃ b : Bool, ∃ t : unitInterval, u=if b then (t.val:PeriodCircle) else ((-t.val:ℝ):PeriodCircle) := by
  haveI : Fact ((0:ℝ)<2) := ⟨by norm_num⟩
  obtain ⟨r,hr,he⟩ := AddCircle.eq_coe_Ico u
  by_cases h : r≤1
  · exact ⟨true,⟨r,hr.1,h⟩,he.symm⟩
  · refine ⟨false,⟨2-r,by linarith [hr.2],by linarith⟩,?_⟩
    rw [← he]
    apply periodic_coord_shift
    right; left; ring

theorem actual_torus_chord_image (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (up : Bool) :
    actualPeriodicTorusHomeo c s hc hs '' range (if up then compactUpperChord c s hc.1.le else compactLowerChord c s hc.1.le) =
    range (torusChordModel up) := by
  rw [compact_chord_face_range]
  ext z
  constructor
  · rintro ⟨p,⟨b,t,rfl⟩,rfl⟩
    refine ⟨if b then (t.val:PeriodCircle) else ((-t.val:ℝ):PeriodCircle),?_⟩
    rw [actualTorus_face,periodic_grid_chord_point]
  · rintro ⟨u,rfl⟩
    obtain ⟨b,t,hu⟩ := periodCircle_half_cover u
    refine ⟨canonicalFacePoint c s hc hs none b (simplexEdgeInput (if up then 2 else 1) t),⟨b,t,rfl⟩,?_⟩
    rw [actualTorus_face,periodic_grid_chord_point,←hu]

theorem torus_chord_cross :
    range (torusChordModel true) ∩ range (torusChordModel false) =
      {(((1:ℝ):PeriodCircle),(0:PeriodCircle))} := by
  ext p
  constructor
  · rintro ⟨⟨u,rfl⟩,⟨v,hv⟩⟩
    have h1 : ((1:ℝ):PeriodCircle) = ((1:ℝ):PeriodCircle)+u := congrArg Prod.fst hv
    have h0 : u=0 := by
      apply add_left_cancel (a := ((1:ℝ):PeriodCircle))
      simpa using h1.symm
    simp [torusChordModel,h0]
  · intro h
    rw [mem_singleton_iff.mp h]
    exact ⟨⟨0,by simp [torusChordModel]⟩,⟨0,rfl⟩⟩

-- Explicit integer unimodular coordinate change, realized on the actual torus.
def torusChordBasisHomeo : PeriodicTorus ≃ₜ PeriodicTorus where
  toFun p := (p.1+((1:ℝ):PeriodCircle),p.1+p.2)
  invFun p := (p.1-((1:ℝ):PeriodCircle),p.2-(p.1-((1:ℝ):PeriodCircle)))
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := (continuous_fst.add continuous_const).prodMk (continuous_fst.add continuous_snd)
  continuous_invFun := (continuous_fst.sub continuous_const).prodMk (continuous_snd.sub (continuous_fst.sub continuous_const))

theorem chord_basis_axes (u : PeriodCircle) :
    torusChordBasisHomeo (u,0)=torusChordModel true u ∧
    torusChordBasisHomeo (0,u)=torusChordModel false u := by
  constructor <;> apply Prod.ext <;> simp [torusChordBasisHomeo,torusChordModel,add_comm]

theorem torus_integer_basis : ∀ p : ℤ×ℤ, ∃! q : ℤ×ℤ, (q.1,q.1+q.2)=p := by
  intro p
  refine ⟨(p.1,p.2-p.1),by simp,?_⟩
  intro q h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  apply Prod.ext
  · exact h1
  · change q.2=p.2-p.1
    simp only [Prod.fst,Prod.snd] at h1 h2
    omega

#print axioms actual_torus_chord_image
#print axioms torus_chord_cross
#print axioms torusChordBasisHomeo
#print axioms torus_integer_basis
end ThomasYauInner
