import EllipticDualConnected
import Mathlib.Data.Int.ModEq
open scoped BigOperators
open Set Classical
noncomputable section
namespace ThomasYauInner

def cellularD2Linear (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) : FaceChain →ₗ[ℤ] EdgeChain where
  toFun := cellularD2 c s hc hs
  map_add' u w := by
    funext e
    simp [cellularD2,add_mul,Finset.sum_add_distrib]
  map_smul' a u := by
    funext e
    simp only [cellularD2,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,Finset.mul_sum]

def cellularH2Equiv (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    LinearMap.ker (cellularD2Linear c s hc hs) ≃ₗ[ℤ] ℤ where
  toFun u := u.val (none,false)
  invFun a := ⟨fun _ => a, (cellularD2_kernel_constants c s hc hs _).mpr ⟨a,rfl⟩⟩
  left_inv u := by
    apply Subtype.ext
    obtain ⟨a,ha⟩ := (cellularD2_kernel_constants c s hc hs u.val).mp u.property
    change (fun _ : FaceLabel => u.val (none,false))=u.val
    rw [ha]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem incidence_sign_unit (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    orientedIncidence (faceBaseLabel (edgeLeftFace e)) (edgeFirstLabel e) (edgeLastLabel e)=1 ∨
    orientedIncidence (faceBaseLabel (edgeLeftFace e)) (edgeFirstLabel e) (edgeLastLabel e) = -1 := by
  have hn := (actual_edge_face_signs c s hc hs e).2
  unfold orientedIncidence at *
  generalize faceCycle (faceBaseLabel (edgeLeftFace e)) = p at hn ⊢
  obtain ⟨i,j,k⟩ := p
  dsimp only at hn ⊢
  split_ifs at hn ⊢ <;> simp_all

/-- The image of the actual D2 incidence map is saturated in the entire edge
chain lattice. This also rules out torsion in its quotient inside ker D1. -/
theorem cellularD2_image_saturated (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : ℤ) (ha : a≠0) (w : EdgeChain) (u : FaceChain)
    (h : cellularD2 c s hc hs u=a • w) : ∃ v : FaceChain,cellularD2 c s hc hs v=w := by
  have hdiv (e : EdgeLabel) : a ∣ u (edgeRightFace c s hc hs e) - u (edgeLeftFace e) := by
    have he := congrFun h e
    rw [cellularD2_edge_formula] at he
    change _ = a*w e at he
    rcases incidence_sign_unit c s hc hs e with hh|hh
    · rw [hh,one_mul] at he
      exact ⟨-w e,by linarith⟩
    · rw [hh,neg_one_mul] at he
      exact ⟨w e,by linarith⟩
  have hres (e : EdgeLabel) : u (edgeLeftFace e)%a=u (edgeRightFace c s hc hs e)%a :=
    Int.modEq_iff_dvd.mpr (hdiv e)
  let f0 : FaceLabel := (none,false)
  have hglobal (f : FaceLabel) : a ∣ u f-u f0 :=
    Int.modEq_iff_dvd.mp (actual_dual_connected_labels c s hc hs (fun f => u f % a) hres f0 f)
  let v : FaceChain := fun f => Classical.choose (hglobal f)
  have hv (f : FaceLabel) : u f-u f0=a*v f := Classical.choose_spec (hglobal f)
  refine ⟨v,funext (fun e => ?_)⟩
  have hu := congrFun h e
  rw [cellularD2_edge_formula] at hu ⊢
  change _ = a*w e at hu
  have hh : u (edgeLeftFace e)-u (edgeRightFace c s hc hs e)=a*(v (edgeLeftFace e)-v (edgeRightFace c s hc hs e)) := by
    rw [mul_sub,← hv,← hv]
    ring
  rw [hh] at hu
  apply mul_left_cancel₀ ha
  linear_combination hu

def cellularH1Boundaries (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Submodule ℤ (LinearMap.ker cellularD1Linear) :=
  (LinearMap.range (cellularD2Linear c s hc hs)).comap (LinearMap.ker cellularD1Linear).subtype

abbrev CellularH1 (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :=
  (LinearMap.ker cellularD1Linear) ⧸ cellularH1Boundaries c s hc hs

theorem cellularH1_torsionFree (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (a : ℤ) (ha : a≠0) (x : CellularH1 c s hc hs) (h : a • x=0) : x=0 := by
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (cellularH1Boundaries c s hc hs) x
  have hw : a • w∈cellularH1Boundaries c s hc hs := by
    apply (Submodule.Quotient.mk_eq_zero (cellularH1Boundaries c s hc hs)).mp
    simpa only [Submodule.Quotient.mk_smul] using h
  obtain ⟨u,hu⟩ := hw
  change cellularD2 c s hc hs u=a • w.val at hu
  obtain ⟨v,hv⟩ := cellularD2_image_saturated c s hc hs a ha w.val u hu
  exact (Submodule.Quotient.mk_eq_zero (cellularH1Boundaries c s hc hs)).mpr ⟨v,hv⟩

#print axioms cellularH2Equiv
#print axioms cellularD2_image_saturated
#print axioms cellularH1_torsionFree
end ThomasYauInner
