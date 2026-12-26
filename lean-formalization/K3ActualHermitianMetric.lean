import K3ActualMetricTransport
import K3DeformAlmostComplexSmooth
noncomputable section
open scoped ContDiff Topology Manifold BigOperators
open Set Filter Function Topology ThomasYauAtlas ThomasYauCompact ThomasYauResidueTransition
namespace ThomasYauDeform
local instance : ChartedSpace H Model := modelChartedSpace

def realDot (u v : H) : ℝ :=
  u.1.re*v.1.re+u.1.im*v.1.im+u.2.re*v.2.re+u.2.im*v.2.im

theorem realDot_nonneg (u : H) : 0≤realDot u u := by
  unfold realDot
  nlinarith [sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.re,sq_nonneg u.2.im]

theorem realDot_pos (u : H) (hu : u≠0) : 0<realDot u u := by
  by_contra! h
  unfold realDot at h
  have h1 : u.1.re=0 := by nlinarith [sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.re,sq_nonneg u.2.im]
  have h2 : u.1.im=0 := by nlinarith [sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.re,sq_nonneg u.2.im]
  have h3 : u.2.re=0 := by nlinarith [sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.re,sq_nonneg u.2.im]
  have h4 : u.2.im=0 := by nlinarith [sq_nonneg u.1.re,sq_nonneg u.1.im,sq_nonneg u.2.re,sq_nonneg u.2.im]
  apply hu
  exact Prod.ext (Complex.ext h1 h2) (Complex.ext h3 h4)

theorem realDot_symm (u v : H) : realDot u v=realDot v u := by unfold realDot; ring

theorem realDot_add (u v a : H) : realDot (u+v) a=realDot u a+realDot v a := by
  simp [realDot,Complex.add_re,Complex.add_im]; ring

theorem realDot_smul (r : ℝ) (u v : H) : realDot (r • u) v=r*realDot u v := by
  simp [realDot,Complex.real_smul,Complex.mul_re,Complex.mul_im]; ring

def localHermitian (k : ℂ) (p : Packet) (z u v : H) : ℝ :=
  realDot u v + realDot (packetI k p z u) (packetI k p z v)

theorem localHermitian_pos (k : ℂ) (p : Packet) (z u : H) (hu : u≠0) :
    0<localHermitian k p z u u :=
  add_pos_of_pos_of_nonneg (realDot_pos u hu) (realDot_nonneg _)

theorem localHermitian_nonneg (k : ℂ) (p : Packet) (z u : H) :
    0≤localHermitian k p z u u :=
  add_nonneg (realDot_nonneg _) (realDot_nonneg _)

theorem localHermitian_I (k : ℂ) (p : Packet) (z u v : H) :
    localHermitian k p z (packetI k p z u) (packetI k p z v)=localHermitian k p z u v := by
  simp only [localHermitian,packetI_square]
  have h : realDot (-u) (-v)=realDot u v := by simp [realDot]
  rw [h,add_comm]

theorem localHermitian_symm (k : ℂ) (p : Packet) (z u v : H) :
    localHermitian k p z u v=localHermitian k p z v u := by
  simp only [localHermitian]
  rw [realDot_symm u v,realDot_symm (packetI k p z u) (packetI k p z v)]

theorem localHermitian_add (k : ℂ) (p : Packet) (z u v a : H) :
    localHermitian k p z (u+v) a=localHermitian k p z u a+localHermitian k p z v a := by
  simp only [localHermitian,packetI_add,realDot_add]; ring

theorem localHermitian_smul (k : ℂ) (p : Packet) (z u v : H) (r : ℝ) :
    localHermitian k p z (r • u) v=r*localHermitian k p z u v := by
  simp only [localHermitian,packetI_real_smul,realDot_smul]; ring

def actualHermitian (w : ActualMetricWeights) (k : ℂ) (p : Packet) (z u v : H) : ℝ :=
  ∑ i : (↑w.s:Set Packet), w.χ i (p.chart.symm z) *
    localHermitian k (i:Packet) (packetTransition p i z) (packetTransitionD p i z u)
      (packetTransitionD p i z v)

theorem actualHermitian_pos (w : ActualMetricWeights) (k : ℂ) (p : Packet) (z u : H)
    (hz : z∈p.B) (hu : u≠0) : 0<actualHermitian w k p z u u := by
  classical
  obtain ⟨i,hi⟩ := weight_pos_exists w (p.chart.symm z)
  have hzi : z∈(packetTransition p i).source :=
    ⟨hz,weight_nonzero_in_packet w i _ hi.ne'⟩
  have hD : packetTransitionD p i z u ≠ 0 := by
    intro h
    apply hu
    exact packetTransitionD_injective p i z hzi (by simpa [packetTransitionD] using h)
  unfold actualHermitian
  apply Finset.sum_pos'
  · intro j hj
    exact mul_nonneg (w.χ.nonneg j _) (localHermitian_nonneg k _ _ _)
  · exact ⟨i,Finset.mem_univ _,mul_pos hi (localHermitian_pos k _ _ _ hD)⟩

theorem actualHermitian_symm (w : ActualMetricWeights) (k : ℂ) (p : Packet) (z u v : H) :
    actualHermitian w k p z u v=actualHermitian w k p z v u := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [localHermitian_symm]

theorem actualHermitian_add (w : ActualMetricWeights) (k : ℂ) (p : Packet) (z u v a : H) :
    actualHermitian w k p z (u+v) a=actualHermitian w k p z u a+actualHermitian w k p z v a := by
  simp only [actualHermitian,map_add,localHermitian_add,mul_add,Finset.sum_add_distrib]

theorem actualHermitian_smul (w : ActualMetricWeights) (k : ℂ) (p : Packet) (z u v : H) (r : ℝ) :
    actualHermitian w k p z (r • u) v=r*actualHermitian w k p z u v := by
  unfold actualHermitian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hD : packetTransitionD p i z (r • u)=r • packetTransitionD p i z u :=
    ((packetTransitionD p i z).restrictScalars ℝ).map_smul r u
  rw [hD,localHermitian_smul]
  ring

theorem actualHermitian_I (w : ActualMetricWeights) (k : ℂ) (hk : k≠0) (p : Packet) (z u v : H)
    (hz : z∈p.B) :
    actualHermitian w k p z (packetI k p z u) (packetI k p z v)=actualHermitian w k p z u v := by
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hwi : w.χ i (p.chart.symm z)=0
  · simp only [hwi,zero_mul]
  · have hzi : z∈(packetTransition p i).source :=
      ⟨hz,weight_nonzero_in_packet w i _ hwi⟩
    have h1 := packetI_actual_compatible k hk p i z u hzi
    have h2 := packetI_actual_compatible k hk p i z v hzi
    change packetTransitionD p i z (packetI k p z u)=
      packetI k i (packetTransition p i z) (packetTransitionD p i z u) at h1
    change packetTransitionD p i z (packetI k p z v)=
      packetI k i (packetTransition p i z) (packetTransitionD p i z v) at h2
    rw [h1,h2,localHermitian_I]

theorem actualHermitian_compatible (w : ActualMetricWeights) (k : ℂ) (p q : Packet) (z u v : H)
    (hz : z∈(packetTransition p q).source) :
    actualHermitian w k q (packetTransition p q z) (packetTransitionD p q z u)
        (packetTransitionD p q z v)=actualHermitian w k p z u v := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [packetTransition_point p q z hz]
  by_cases hwi : w.χ i (p.chart.symm z)=0
  · simp only [hwi,zero_mul]
  · have hiA := weight_nonzero_in_packet w i _ hwi
    rw [packetTransition_comp_derivative p q i z hz hiA u,
      packetTransition_comp_derivative p q i z hz hiA v]
    have he : packetTransition q i (packetTransition p q z)=packetTransition p i z := by
      change (i:Packet).chart (q.chart.symm (packetTransition p q z))=
        (i:Packet).chart (p.chart.symm z)
      rw [packetTransition_point p q z hz]
    rw [he]

#print axioms actualHermitian_compatible
#print axioms actualHermitian_pos
#print axioms actualHermitian_I
#print axioms actualHermitian_add
#print axioms actualHermitian_smul
end ThomasYauDeform
