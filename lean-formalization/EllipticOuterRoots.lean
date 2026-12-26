import EllipticBaseTriangulation
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def branchVertex (c s : ℝ) (i : Fin 3) : ℂ :=
  if i=0 then -(c:ℂ)*(s:ℂ)^2 else if i=1 then Complex.I*(s:ℂ)^2 else -Complex.I*(s:ℂ)^2

def faceNormal (c : ℝ) (i : Fin 3) : ℂ :=
  if i=0 then 1 else if i=1 then -1+(c:ℂ)*Complex.I else -1-(c:ℂ)*Complex.I

def actualBaryCoord (c s : ℝ) (i : Fin 3) (x : ℂ) : ℝ :=
  baryCoord i (triangleInverse c s x)

theorem faceNormal_ne (c : ℝ) (i : Fin 3) : faceNormal c i≠0 := by
  fin_cases i <;> intro h
  all_goals
    have hh := congrArg Complex.re h
    norm_num [faceNormal,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide,Complex.mul_re] at hh

theorem actualBaryCoord_vertex (c s : ℝ) (hc : 0<c) (hs : s≠0) (i j : Fin 3) :
    actualBaryCoord c s i (branchVertex c s j)=if i=j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [actualBaryCoord,baryCoord,triangleInverse,branchVertex,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide,pow_two,Complex.mul_re,Complex.mul_im] <;> field_simp [hc.ne',hs] <;> ring

theorem faceNormal_re (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) (x v : ℂ) :
    (faceNormal c i*(x-v)).re =
      (if i=0 then c*s^2 else 2*c*s^2)*(actualBaryCoord c s i v-actualBaryCoord c s i x) := by
  fin_cases i <;>
    norm_num [faceNormal,actualBaryCoord,baryCoord,triangleInverse,show (2:Fin 3)≠0 by decide,
      show (2:Fin 3)≠1 by decide,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im] <;>
    field_simp [hc.ne',hs] <;> ring

theorem outer_face_normal_nonneg (c s : ℝ) (hc : 0<c) (hs : s≠0) (i j : Fin 3)
    (x : ℂ) (hx : x∈actualOuterFace c s i) :
    0≤(faceNormal c i*(x-branchVertex c s j)).re := by
  obtain ⟨p,hp,rfl⟩ := hx
  have hb : actualBaryCoord c s i (triangleParam c s p)≤0 := by
    unfold actualBaryCoord
    rw [show triangleInverse c s (triangleParam c s p)=p from (actualBaryHomeo c s hc hs).symm_apply_apply p]
    exact hp.1
  rw [faceNormal_re c s hc hs,actualBaryCoord_vertex c s hc hs]
  have hh : 0≤(if i=0 then c*s^2 else 2*c*s^2) := by split <;> positivity
  have hh' : 0≤(if i=j then (1:ℝ) else 0)-actualBaryCoord c s i (triangleParam c s p) := by split <;> linarith
  exact mul_nonneg hh hh'

def exteriorRoot (c s : ℝ) (i : Fin 3) (x : ℂ) : ℂ :=
  (root (faceNormal c i*(x-branchVertex c s 0))*
   root (faceNormal c i*(x-branchVertex c s 1))*
   root (faceNormal c i*(x-branchVertex c s 2)))/(root (faceNormal c i))^3

theorem exteriorRoot_sq (c s : ℝ) (i : Fin 3) (x : ℂ) : exteriorRoot c s i x^2=scaledQ c s x := by
  have hN : faceNormal c i≠0 := faceNormal_ne c i
  have hNroot : root (faceNormal c i)≠0 := by
    intro h
    have hh := root_sq (faceNormal c i)
    rw [h,zero_pow (by norm_num : 2≠0)] at hh
    exact hN hh.symm
  unfold exteriorRoot
  rw [div_pow,mul_pow,mul_pow,root_sq,root_sq,root_sq,show (root (faceNormal c i)^3)^2 =
    (root (faceNormal c i)^2)^3 by ring,root_sq]
  unfold branchVertex scaledQ
  simp [show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]
  field_simp [hN]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem exteriorRoot_cont (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    ContinuousOn (exteriorRoot c s i) (actualOuterFace c s i) := by
  intro x hx
  have hroot (j : Fin 3) : ContinuousAt (fun z : ℂ => root (faceNormal c i*(z-branchVertex c s j))) x :=
    ContinuousAt.comp' (f := fun z : ℂ => faceNormal c i*(z-branchVertex c s j)) (g := root)
      (root_cont_at (Or.inl (outer_face_normal_nonneg c s hc hs i j x hx))) (by fun_prop)
  exact (((hroot 0).mul (hroot 1)).mul (hroot 2)).div_const _ |>.continuousWithinAt

#print axioms exteriorRoot_sq
#print axioms exteriorRoot_cont
end ThomasYauInner
