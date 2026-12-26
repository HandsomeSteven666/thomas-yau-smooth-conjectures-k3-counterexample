import K3ActualHermitianMetric
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
noncomputable section
open scoped ContDiff Topology Manifold BigOperators
open Set Filter Function Topology ThomasYauAtlas ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauDeform
local instance : ChartedSpace H Model := modelChartedSpace
local instance : T2Space Model := actualModel_hausdorff
local instance : IsManifold (𝓘(ℝ,H)) ∞ Model := actualModel_real_smooth

theorem packetChart_inverse_smoothAt (p : Packet) (z : H) (hz : z∈p.B) :
    ContMDiffAt (𝓘(ℝ,H)) (𝓘(ℝ,H)) ∞ p.chart.symm z := by
  apply contMDiffAt_symm_of_mem_maximalAtlas _ hz
  exact IsManifold.subset_maximalAtlas (I:=𝓘(ℝ,H)) (n:=∞) ⟨p,rfl⟩

theorem actualWeight_smoothAt (w : ActualMetricWeights) (i : (↑w.s:Set Packet))
    (p : Packet) (z : H) (hz : z∈p.B) :
    ContDiffAt ℝ ∞ (fun y=>w.χ i (p.chart.symm y)) z :=
  contMDiffAt_iff_contDiffAt.mp
    ((w.χ i).contMDiff.contMDiffAt.comp z (packetChart_inverse_smoothAt p z hz))

theorem realDot_smoothAt {f g : H→H} {z : H}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) :
    ContDiffAt ℝ ∞ (fun x=>realDot (f x) (g x)) z := by
  have f1 := Complex.reCLM.contDiff.contDiffAt.comp z hf.fst
  have f2 := Complex.imCLM.contDiff.contDiffAt.comp z hf.fst
  have f3 := Complex.reCLM.contDiff.contDiffAt.comp z hf.snd
  have f4 := Complex.imCLM.contDiff.contDiffAt.comp z hf.snd
  have g1 := Complex.reCLM.contDiff.contDiffAt.comp z hg.fst
  have g2 := Complex.imCLM.contDiff.contDiffAt.comp z hg.fst
  have g3 := Complex.reCLM.contDiff.contDiffAt.comp z hg.snd
  have g4 := Complex.imCLM.contDiff.contDiffAt.comp z hg.snd
  exact (((f1.mul g1).add (f2.mul g2)).add (f3.mul g3)).add (f4.mul g4)

theorem packetI_real_expand (k : ℂ) (q : Packet) (y v : H) :
    packetI k q y v =
    v.1.re • packetI k q y (1,0) + v.1.im • packetI k q y (Complex.I,0) +
    v.2.re • packetI k q y (0,1) + v.2.im • packetI k q y (0,Complex.I) := by
  have hv : v = v.1.re • ((1,0):H) + v.1.im • ((Complex.I,0):H) +
    v.2.re • ((0,1):H) + v.2.im • ((0,Complex.I):H) := by
    apply Prod.ext <;> apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
  conv_lhs => rw [hv]
  simp only [packetI_add,packetI_real_smul]

theorem packetI_smooth_composedAt (k : ℂ) (hk : k≠0) (q : Packet) {f g : H→H} {z : H}
    (hf : ContDiffAt ℝ ∞ f z) (hg : ContDiffAt ℝ ∞ g z) (hz : f z∈q.B) :
    ContDiffAt ℝ ∞ (fun y=>packetI k q (f y) (g y)) z := by
  have hI (v : H) : ContDiffAt ℝ ∞ (fun y=>packetI k q (f y) v) z :=
    ((packetI_smooth k hk q v).contDiffAt (q.openB.mem_nhds hz)).comp z hf
  have g1 := Complex.reCLM.contDiff.contDiffAt.comp z hg.fst
  have g2 := Complex.imCLM.contDiff.contDiffAt.comp z hg.fst
  have g3 := Complex.reCLM.contDiff.contDiffAt.comp z hg.snd
  have g4 := Complex.imCLM.contDiff.contDiffAt.comp z hg.snd
  have he : (fun y=>packetI k q (f y) (g y)) =
      (fun y=>(g y).1.re • packetI k q (f y) (1,0) + (g y).1.im • packetI k q (f y) (Complex.I,0) +
        (g y).2.re • packetI k q (f y) (0,1) + (g y).2.im • packetI k q (f y) (0,Complex.I)) :=
    funext (fun y=>packetI_real_expand k q (f y) (g y))
  rw [he]
  exact (((g1.smul (hI (1,0))).add (g2.smul (hI (Complex.I,0)))).add
    (g3.smul (hI (0,1)))).add (g4.smul (hI (0,Complex.I)))

theorem metric_local_term_smoothAt (k : ℂ) (hk : k≠0) (p q : Packet) (z u v : H)
    (hz : z∈(packetTransition p q).source) :
    ContDiffAt ℝ ∞ (fun y=>localHermitian k q (packetTransition p q y)
      (packetTransitionD p q y u) (packetTransitionD p q y v)) z := by
  let C := packetTransition p q
  have hC : ContDiffOn ℂ ∞ C C.source := p.smooth_overlap q
  have hA := (hC.contDiffAt (C.open_source.mem_nhds hz)).restrict_scalars (𝕜:=ℝ)
  have hD0 : ContDiffOn ℂ ∞ (fderiv ℂ C) C.source := hC.fderiv_of_isOpen C.open_source (by simp)
  have hD := hD0.contDiffAt (C.open_source.mem_nhds hz)
  have hDu := (hD.clm_apply (contDiffAt_const (c:=u))).restrict_scalars (𝕜:=ℝ)
  have hDv := (hD.clm_apply (contDiffAt_const (c:=v))).restrict_scalars (𝕜:=ℝ)
  have hq : C z∈q.B := (C.map_source hz).1
  exact (realDot_smoothAt hDu hDv).add
    (realDot_smoothAt (packetI_smooth_composedAt k hk q hA hDu hq)
       (packetI_smooth_composedAt k hk q hA hDv hq))

theorem actualHermitian_smooth (w : ActualMetricWeights) (k : ℂ) (hk : k≠0)
    (p : Packet) (u v : H) : ContDiffOn ℝ ∞ (fun y=>actualHermitian w k p y u v) p.B := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  unfold actualHermitian
  apply ContDiffAt.sum
  intro i hi
  have hW := actualWeight_smoothAt w i p z hz
  by_cases hx : p.chart.symm z∈tsupport (w.χ i)
  · exact hW.mul (metric_local_term_smoothAt k hk p i z u v ⟨hz,w.subordinate i hx⟩)
  · have hp : ContinuousAt p.chart.symm z :=
      p.chart.symm.continuousOn.continuousAt (p.openB.mem_nhds hz)
    have hev : ∀ᶠ y in 𝓝 z, p.chart.symm y∈(tsupport (w.χ i))ᶜ :=
      hp.tendsto ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)
    apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
    filter_upwards [hev] with y hy
    have hzero : w.χ i (p.chart.symm y)=0 := by
      exact not_ne_iff.mp (fun h=>hy (subset_tsupport _ h))
    simp only [hzero,zero_mul]

#print axioms actualHermitian_smooth
end ThomasYauDeform
