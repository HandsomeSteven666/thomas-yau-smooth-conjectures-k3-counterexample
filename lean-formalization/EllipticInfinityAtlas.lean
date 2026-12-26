import EllipticAffineOrientation
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
namespace ThomasYauInner

def puncturedInfinityDomain (R : ℝ) : Set ℂ := Metric.ball 0 (1/R) ∩ {0}ᶜ

theorem puncturedInfinityDomain_open (R : ℝ) : IsOpen (puncturedInfinityDomain R) :=
  isOpen_ball.inter isClosed_singleton.isOpen_compl

def infinityX (z : ℂ) : ℂ := (1/z)^2
def infinityY (c s : ℝ) (z : ℂ) : ℂ := (1/z)^3*root (infinityRatio c s z)
def infinityCoord (c s : ℝ) (p : ℂ × ℂ) : ℂ := p.1*root (ratioX c s p.1)/p.2

def puncturedInfinityParam (c s R : ℝ) (hc : 0<c) (hR : 0<R)
    (z : puncturedInfinityDomain R) : Scaled c s := by
  have hn : ‖z.val‖<1/R := by
    have hh := z.property.1
    change z.val∈Metric.ball (0:ℂ) (1/R) at hh
    rwa [Metric.mem_ball,dist_zero_right] at hh
  have hz : z.val≠0 := z.property.2
  let D : capDisk 1 R := ⟨z.val,by
    change z.val∈Metric.closedBall (0:ℂ) (‖(1:ℂ)‖/R)
    simpa [Metric.mem_closedBall,dist_zero_right,norm_one] using hn.le⟩
  exact (outerParam c s R hc hR ⟨1/z.val,capDisk_inv_outer _ one_ne_zero R hR D hz⟩).val

theorem puncturedInfinityParam_actual (c s R : ℝ) (hc : 0<c) (hR : 0<R)
    (z : puncturedInfinityDomain R) :
    (puncturedInfinityParam c s R hc hR z).val=(infinityX z.val,infinityY c s z.val) := by
  unfold puncturedInfinityParam
  rw [outerParam_val]
  unfold scaledGraph infinityX infinityY annulusY
  rw [infinityRatio_inv c s z.val z.property.2]

theorem puncturedInfinity_agrees (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (z : puncturedInfinityDomain R) :
    (puncturedInfinityParam c s R hc.1 hR z : OnePoint (Scaled c s))=
      (infinityOpenHomeo c s R hc hR hss ⟨z.val,z.property.1⟩).val := by
  symm
  let D : capDisk 1 R := ⟨z.val,by
    change z.val∈Metric.closedBall (0:ℂ) (‖(1:ℂ)‖/R)
    have hh := z.property.1
    change z.val∈Metric.ball (0:ℂ) (1/R) at hh
    rw [Metric.mem_ball,dist_zero_right] at hh
    simpa [Metric.mem_closedBall,dist_zero_right,norm_one] using hh.le⟩
  have hz : z.val≠0 := z.property.2
  change ellipticDiskMap c s R hc.1 hR 1 one_ne_zero D=_
  rw [ellipticDiskMap_ne _ _ _ _ _ _ _ _ hz]
  rfl

def infinityAffineChart (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    AffineComplexChart c s := by
  let U := puncturedInfinityDomain R
  let H := infinityOpenHomeo c s R hc hR hss
  let p := puncturedInfinityParam c s R hc.1 hR
  let i : U → Metric.ball (0:ℂ) (1/R) := fun z => ⟨z.val,z.property.1⟩
  have hi : IsOpenEmbedding i := by
    have hset : IsOpen {x : Metric.ball (0:ℂ) (1/R) | x.val≠0} :=
      isOpen_ne.preimage continuous_subtype_val
    let e : U ≃ₜ {x : Metric.ball (0:ℂ) (1/R) | x.val≠0} :=
      ⟨⟨fun z => ⟨i z,z.property.2⟩,fun z => ⟨z.val.val,z.val.property,z.property⟩,
        fun _ => rfl,fun _ => rfl⟩,(continuous_subtype_val.subtype_mk _).subtype_mk _,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    exact hset.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding
  have hop : IsOpenEmbedding p := by
    apply (OnePoint.isOpenEmbedding_coe (X := Scaled c s)).of_comp
    have he : (OnePoint.some ∘ p) = (Subtype.val : infinityOpen c s R → OnePoint (Scaled c s)) ∘ H ∘ i :=
      funext (puncturedInfinity_agrees c s R hc hR hss)
    rw [he]
    exact (infinityOpen_open c s R hc hR hss).isOpenEmbedding_subtypeVal.comp (H.isOpenEmbedding.comp hi)
  have hnorm (z : ℂ) (hz : z∈U) : ‖z‖≤1/R := by
    have hh := hz.1
    change z∈Metric.ball (0:ℂ) (1/R) at hh
    rw [Metric.mem_ball,dist_zero_right] at hh
    exact hh.le
  have hX : DifferentiableOn ℂ infinityX U := by
    intro z hz
    exact (((differentiableAt_const (1:ℂ)).div differentiableAt_id hz.2).pow 2).differentiableWithinAt
  have hY : DifferentiableOn ℂ (infinityY c s) U := by
    intro z hz
    have hp := infinityRatio_positive c s R hc hR hss z (hnorm z hz)
    have hd : DifferentiableAt ℂ (infinityRatio c s) z := by unfold infinityRatio; fun_prop
    unfold infinityY root
    exact ((((differentiableAt_const (1:ℂ)).div differentiableAt_id hz.2).pow 3).mul
      (hd.cpow_const (Or.inl hp))).differentiableWithinAt
  refine ⟨U,puncturedInfinityDomain_open R,p,hop,infinityX,infinityY c s,hX,hY,
    puncturedInfinityParam_actual c s R hc.1 hR,infinityCoord c s,?_ ,?_⟩
  · intro z
    have hx0 : infinityX z.val≠0 := pow_ne_zero _ (div_ne_zero one_ne_zero z.property.2)
    have hroot : root (infinityRatio c s z.val)≠0 :=
      infinity_root_nonzero c s R hc hR hss z.val (hnorm z.val z.property)
    have hy0 : infinityY c s z.val≠0 := mul_ne_zero (pow_ne_zero _ (div_ne_zero one_ne_zero z.property.2)) hroot
    have hpos : 0<(ratioX c s (infinityX z.val)).re := by
      unfold infinityX
      rw [ratioX_square,infinityRatio_inv c s z.val z.property.2]
      exact infinityRatio_positive c s R hc hR hss z.val (hnorm z.val z.property)
    have hr : DifferentiableAt ℂ (ratioX c s) (infinityX z.val) := by
      unfold ratioX
      have hid : DifferentiableAt ℂ (fun x : ℂ => x) (infinityX z.val) := differentiableAt_id
      exact ((differentiableAt_const _).add ((differentiableAt_const _).div hid hx0)).mul
        ((differentiableAt_const _).add ((differentiableAt_const _).div (hid.pow 2) (pow_ne_zero _ hx0)))
    have hd : DifferentiableAt ℂ (fun x => x*root (ratioX c s x)) (infinityX z.val) := by
      unfold root
      exact differentiableAt_id.mul (hr.cpow_const (Or.inl hpos))
    rw [puncturedInfinityParam_actual]
    have hD : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1*root (ratioX c s p.1))
      (infinityX z.val,infinityY c s z.val) := hd.comp (infinityX z.val,infinityY c s z.val) (show DifferentiableAt ℂ (fun p : ℂ × ℂ => p.1) (infinityX z.val,infinityY c s z.val) from differentiableAt_fst)
    have hInv : DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2⁻¹) (infinityX z.val,infinityY c s z.val) :=
      (show DifferentiableAt ℂ (fun p : ℂ × ℂ => p.2) _ from differentiableAt_snd).inv hy0
    simpa [infinityCoord,div_eq_mul_inv] using hD.mul hInv
  · intro z
    rw [puncturedInfinityParam_actual]
    unfold infinityCoord infinityX infinityY
    rw [ratioX_square,infinityRatio_inv c s z.val z.property.2]
    have hz0 : z.val≠0 := z.property.2
    have hroot := infinity_root_nonzero c s R hc hR hss z.val (hnorm z.val z.property)
    field_simp [hz0,hroot] <;> ring

#print axioms infinityAffineChart
#print axioms puncturedInfinity_agrees
end ThomasYauInner
