import EllipticProjectionFibres
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart
namespace ThomasYauInner

def inftyBaseCoord : OnePoint ℂ→ℂ := OnePoint.rec 0 Inv.inv

theorem infinity_disk_square (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (z : capDisk 1 R) :
    inftyBaseCoord (compactEllipticProjection c s (ellipticDiskMap c s R hc.1 hR 1 one_ne_zero z)) = z.val^2 := by
  by_cases hz : z.val=0
  · simp [ellipticDiskMap,hz,compactEllipticProjection,inftyBaseCoord] <;> rfl
  · rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz]
    change ((outerParam c s R hc.1 hR ⟨1/z.val,capDisk_inv_outer _ one_ne_zero R hR z hz⟩).val.val.1)⁻¹=z.val^2
    rw [outerParam_val]
    change ((1/z.val)^2)⁻¹=z.val^2
    rw [one_div,inv_pow,inv_inv]

def infinityDiskHomeo (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    capDisk 1 R ≃ₜ Set.range (ellipticDiskMap c s R hc.1 hR 1 one_ne_zero) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  haveI : CompactSpace (capDisk 1 R) := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f := ellipticDiskMap c s R hc.1 hR 1 one_ne_zero
  let g : capDisk 1 R→Set.range f := fun z => ⟨f z,⟨z,rfl⟩⟩
  have hgc : Continuous g := (ellipticDiskMap_cont c s R hc hR hss 1 one_ne_zero).subtype_mk _
  have hgi : Function.Injective g := fun z u h => ellipticDiskMap_injective c s R hc hR hss 1 one_ne_zero (congrArg Subtype.val h)
  have hgs : Function.Surjective g := by rintro ⟨p,z,rfl⟩; exact ⟨z,rfl⟩
  exact (hgc.isClosedEmbedding hgi).isEmbedding.toHomeomorphOfSurjective hgs

def infinityOpen (c s R : ℝ) : Set (OnePoint (Scaled c s)) :=
  ((↑) '' {p : Scaled c s | ‖p.val.1‖≤R^2})ᶜ

theorem infinityOpen_open (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    IsOpen (infinityOpen c s R) := by
  have hK : IsCompact (innerPiece c s R) :=
    innerPiece_compact c s R R ⟨hc.1.le,hc.2.le⟩ hR le_rfl hss
  haveI : CompactSpace (innerPiece c s R) := isCompact_iff_compactSpace.mp hK
  let e := scaledInnerHomeo c s R
  haveI : CompactSpace (scaledInner c s R) := e.symm.compactSpace
  have hC : IsCompact (scaledInner c s R) := isCompact_iff_compactSpace.mpr inferInstance
  exact OnePoint.isOpen_compl_image_coe.mpr ⟨hC.isClosed,hC⟩

theorem infinityOpen_mem (c s R : ℝ) (p : Scaled c s) :
    (p : OnePoint (Scaled c s))∈infinityOpen c s R ↔ R^2<‖p.val.1‖ := by
  simp [infinityOpen,not_le]

theorem infinityDisk_open_preimage (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R)
    (z : capDisk 1 R) :
    ellipticDiskMap c s R hc.1 hR 1 one_ne_zero z∈infinityOpen c s R ↔ ‖z.val‖<1/R := by
  by_cases hz : z.val=0
  · simp [ellipticDiskMap,hz,infinityOpen,div_pos one_pos hR,hR]
  · rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz,infinityOpen_mem,outerParam_val]
    change R^2<‖(1/z.val)^2‖ ↔ ‖z.val‖<1/R
    rw [norm_pow,norm_div,norm_one,sq_lt_sq₀ hR.le (div_nonneg one_pos.le (norm_nonneg _))]
    rw [lt_div_iff₀ (norm_pos_iff.mpr hz),lt_div_iff₀ hR]
    rw [mul_comm]

theorem infinityOpen_subset_range (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    infinityOpen c s R⊆Set.range (ellipticDiskMap c s R hc.1 hR 1 one_ne_zero) := by
  intro p hp
  induction p using OnePoint.rec with
  | infty =>
    exact ⟨⟨0,by simp [capDisk,div_nonneg one_pos.le hR.le,hR.le]⟩,by simp [ellipticDiskMap]⟩
  | coe p =>
    have he := (infinityOpen_mem c s R p).mp hp
    obtain ⟨w,hw⟩ := (outerParam_bij c s R hc hR hss).2 ⟨p,he.le⟩
    have hw0 := norm_pos_iff.mp (hR.trans_le w.property)
    let z : capDisk 1 R := ⟨1/w.val,by
      change 1/w.val∈Metric.closedBall (0:ℂ) (‖(1:ℂ)‖/R)
      rw [Metric.mem_closedBall,dist_zero_right,norm_div,norm_one]
      exact div_le_div_of_nonneg_left one_pos.le hR w.property⟩
    have hz : z.val≠0 := div_ne_zero one_ne_zero hw0
    refine ⟨z,?_⟩
    rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz]
    have hh : (⟨1/z.val,capDisk_inv_outer 1 one_ne_zero R hR z hz⟩ : outerW R)=w := Subtype.ext (by dsimp [z]; field_simp [hw0])
    rw [hh,hw]

#print axioms infinity_disk_square
#print axioms infinityDiskHomeo
#print axioms infinityOpen_open
#print axioms infinityDisk_open_preimage
#print axioms infinityOpen_subset_range
end ThomasYauInner
