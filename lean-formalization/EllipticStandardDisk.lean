import EllipticTriangularCW
import Mathlib.Analysis.Convex.GaugeRescale
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def sumShear : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (p.1+p.2,p.2)
  invFun p := (p.1-p.2,p.2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem triangleSimplex_interior :
    interior triangleSimplex = {p : ℝ × ℝ | triangleInterior₂ p} := by
  have he : triangleSimplex =
      (Prod.fst ⁻¹' Ici (0:ℝ)) ∩ (Prod.snd ⁻¹' Ici (0:ℝ)) ∩
        ((Prod.fst ∘ sumShear) ⁻¹' Iic (1:ℝ)) := by
    ext p
    exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
  rw [he,interior_inter,interior_inter,
    ← isOpenMap_fst.preimage_interior_eq_interior_preimage continuous_fst,
    ← isOpenMap_snd.preimage_interior_eq_interior_preimage continuous_snd,
    ← (isOpenMap_fst.comp sumShear.isOpenMap).preimage_interior_eq_interior_preimage (continuous_fst.comp sumShear.continuous),
    interior_Ici,interior_Iic]
  ext p
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩⟩

theorem triangleSimplex_convex : Convex ℝ triangleSimplex := by
  intro x hx y hy a b ha hb hab
  have h1 := mul_nonneg ha hx.1
  have h2 := mul_nonneg hb hy.1
  have h3 := mul_nonneg ha hx.2.1
  have h4 := mul_nonneg hb hy.2.1
  have h5 := mul_nonneg ha (sub_nonneg.mpr hx.2.2)
  have h6 := mul_nonneg hb (sub_nonneg.mpr hy.2.2)
  change 0≤a*x.1+b*y.1 ∧ 0≤a*x.2+b*y.2 ∧ a*x.1+b*y.1+(a*x.2+b*y.2)≤1
  exact ⟨by linarith,by linarith,by nlinarith⟩

theorem triangleSimplex_disk_exists :
    ∃ h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ),
      h '' interior triangleSimplex=ball 0 1 ∧
      h '' triangleSimplex=closedBall 0 1 ∧ h '' frontier triangleSimplex=sphere 0 1 := by
  have hne : (interior triangleSimplex).Nonempty := by
    rw [triangleSimplex_interior]
    exact ⟨(1/3,1/3),by norm_num [triangleInterior₂]⟩
  obtain ⟨h,hi,hc,hf⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    triangleSimplex_convex hne triangleSimplex_compact.isBounded
  rw [triangleSimplex_compact.isClosed.closure_eq] at hc
  exact ⟨h,hi,hc,hf⟩

def triangleDiskAmbient : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := Classical.choose triangleSimplex_disk_exists

theorem triangleDiskAmbient_sets :
    triangleDiskAmbient '' interior triangleSimplex=ball 0 1 ∧
    triangleDiskAmbient '' triangleSimplex=closedBall 0 1 ∧
    triangleDiskAmbient '' frontier triangleSimplex=sphere 0 1 :=
  Classical.choose_spec triangleSimplex_disk_exists

def squareBallToTriangle : closedBall (0:ℝ × ℝ) 1 ≃ₜ triangleSimplex :=
  ((triangleDiskAmbient).subtype (fun x => by
    rw [← triangleDiskAmbient_sets.2.1]
    exact ⟨fun h => ⟨x,h,rfl⟩,fun ⟨y,hy,he⟩ => (triangleDiskAmbient.injective he) ▸ hy⟩)).symm

def finTwoBallToTriangle : closedBall (0:Fin 2→ℝ) 1 ≃ₜ triangleSimplex := by
  let H := IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have he (x : Fin 2→ℝ) : x∈closedBall (0:Fin 2→ℝ) 1 ↔ H x∈closedBall (0:ℝ×ℝ) 1 := by
    change dist x 0≤1 ↔ dist (H x) 0≤1
    have hz : H 0=(0:ℝ×ℝ) := rfl
    rw [← hz,H.isometry.dist_eq]
  exact (H.toHomeomorph.subtype he).trans squareBallToTriangle

#print axioms triangleSimplex_disk_exists
#print axioms finTwoBallToTriangle
theorem finTwoBallToTriangle_open (x : closedBall (0:Fin 2→ℝ) 1) :
    x.val∈ball (0:Fin 2→ℝ) 1 ↔ finTwoBallToTriangle x∈strictTriangle := by
  let H := IsometryEquiv.piFinTwo (fun _ : Fin 2 => ℝ)
  have hz : H 0=(0:ℝ×ℝ) := rfl
  have hh : x.val∈ball (0:Fin 2→ℝ) 1 ↔ H x.val∈ball (0:ℝ×ℝ) 1 := by
    change dist x.val 0<1 ↔ dist (H x.val) 0<1
    rw [← hz,H.isometry.dist_eq]
  rw [hh,← triangleDiskAmbient_sets.1]
  change H x.val∈triangleDiskAmbient '' interior triangleSimplex ↔
    triangleInterior₂ (triangleDiskAmbient.symm (H x.val))
  rw [← show triangleDiskAmbient.symm (H x.val)∈interior triangleSimplex ↔
      triangleInterior₂ (triangleDiskAmbient.symm (H x.val)) from by rw [triangleSimplex_interior]; rfl]
  exact ⟨fun ⟨y,hy,he⟩ => by rw [← he,triangleDiskAmbient.symm_apply_apply]; exact hy,
    fun h => ⟨_,h,triangleDiskAmbient.apply_symm_apply _⟩⟩

def actualClosedDiskHomeo (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel) :
    closedBall (0:Fin 2→ℝ) 1 ≃ₜ range (facePoint c s hc hs f) :=
  finTwoBallToTriangle.trans (actualClosedFaceHomeo c s hc hs f)

theorem actualClosedDiskHomeo_open (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (f : FaceLabel)
    (x : closedBall (0:Fin 2→ℝ) 1) :
    x.val∈ball (0:Fin 2→ℝ) 1 ↔ (actualClosedDiskHomeo c s hc hs f x).val∈openFaceCell c s hc hs f := by
  rw [finTwoBallToTriangle_open]
  constructor
  · exact actual_face_strict_inside c s hc hs f _
  · intro h
    by_contra hn
    exact h.2 (actual_face_boundary_skeleton c s hc hs f _ hn)

#print axioms actualClosedDiskHomeo
#print axioms actualClosedDiskHomeo_open
end ThomasYauInner
