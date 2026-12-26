import K3DeformBaseAtlas
noncomputable section
open scoped ContDiff Topology Manifold
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas ThomasYauCompact ThomasYauTransitions ThomasYauResidueTransition
namespace ThomasYauDeform

def packetBeta (p : Packet) (z u v : H) : ℝ :=
    beta p.kind (p.ι z) (fderiv ℂ p.ι z u) (fderiv ℂ p.ι z v)

theorem base_packet_overlap (p q : Packet) (U : Set E) (R : E→E)
    (hU : IsOpen U) (hR : ContDiffOn ℂ ∞ R U)
    (h : ∀ (m : Model) (hi : m∈domain p.kind) (hj : m∈domain q.kind),
      (coord p.kind ⟨m,hi⟩).val∈U ∧ R (coord p.kind ⟨m,hi⟩).val=(coord q.kind ⟨m,hj⟩).val)
    (hΩ : ∀ (m : Model) (hi : m∈domain p.kind) (hj : m∈domain q.kind) (v w : E),
      beta q.kind (coord q.kind ⟨m,hj⟩).val
        (fderiv ℂ R (coord p.kind ⟨m,hi⟩).val v) (fderiv ℂ R (coord p.kind ⟨m,hi⟩).val w)=
        beta p.kind (coord p.kind ⟨m,hi⟩).val v w)
    (z u v : H) (hz : z∈(p.chart.symm ≫ₕ q.chart).source) :
    packetBeta q ((p.chart.symm ≫ₕ q.chart) z)
      (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z u) (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z v)=
        packetBeta p z u v := by
  let C := p.chart.symm ≫ₕ q.chart
  have hcoord (x : H) (hx : x∈C.source) :
      p.ι x∈U ∧ R (p.ι x)=q.ι (C x) := by
    have hxB : x∈p.B := hx.1
    have hpa : p.chart.symm x∈p.A := p.chart.map_target hxB
    have hqa : p.chart.symm x∈q.A := hx.2
    have hh := h (p.chart.symm x) (p.A_domain hpa) (q.A_domain hqa)
    rw [p.chart_inv_coord x hxB] at hh
    refine ⟨hh.1,hh.2.trans ?_⟩
    have hC : C x∈q.B := (q.chart.map_source hqa)
    have hEq : q.chart.symm (C x)=p.chart.symm x := q.chart.left_inv hqa
    have hs : (⟨q.chart.symm (C x),q.A_domain (q.chart.map_target hC)⟩ : domain q.kind)=
        ⟨p.chart.symm x,q.A_domain hqa⟩ := Subtype.ext hEq
    rw [←hs,q.chart_inv_coord (C x) hC]
  have hCi := (p.smooth_overlap q).contDiffAt (C.open_source.mem_nhds hz)
  have hzi : z∈p.B := hz.1
  have hzq : C z∈q.B := q.chart.map_source hz.2
  have hpι := (p.smoothι.contDiffAt (p.openB.mem_nhds hzi)).differentiableAt (by simp)
  have hqι := (q.smoothι.contDiffAt (q.openB.mem_nhds hzq)).differentiableAt (by simp)
  have hRi := (hR.contDiffAt (hU.mem_nhds (hcoord z hz).1)).differentiableAt (by simp)
  have hCd := hCi.differentiableAt (by simp)
  have h₁ := hRi.hasFDerivAt.comp z hpι.hasFDerivAt
  have h₂ := hqι.hasFDerivAt.comp z hCd.hasFDerivAt
  have he : R∘p.ι =ᶠ[𝓝 z] q.ι∘C := by
    filter_upwards [C.open_source.mem_nhds hz] with x hx
    exact (hcoord x hx).2
  have hder := (h₁.congr_of_eventuallyEq he.symm).unique h₂
  have hdu (a : H) : fderiv ℂ R (p.ι z) (fderiv ℂ p.ι z a)=
      fderiv ℂ q.ι (C z) (fderiv ℂ C z a) := congrArg (fun L : H→L[ℂ]E=>L a) hder
  have hpa : p.chart.symm z∈p.A := p.chart.map_target hzi
  have hqa : p.chart.symm z∈q.A := hz.2
  have hιp := p.chart_inv_coord z hzi
  have hιq : (coord q.kind ⟨p.chart.symm z,q.A_domain hqa⟩).val=q.ι (C z) := by
    have hs : (⟨q.chart.symm (C z),q.A_domain (q.chart.map_target hzq)⟩ : domain q.kind)=
        ⟨p.chart.symm z,q.A_domain hqa⟩ := Subtype.ext (q.chart.left_inv hqa)
    rw [←hs,q.chart_inv_coord _ hzq]
  have hh := hΩ _ (p.A_domain hpa) (q.A_domain hqa) (fderiv ℂ p.ι z u) (fderiv ℂ p.ι z v)
  rw [hιp,hιq,hdu u,hdu v] at hh
  exact hh


theorem all_packet_base_compatible (p q : Packet) (z u v : H)
    (hz : z∈(p.chart.symm ≫ₕ q.chart).source) :
    packetBeta q ((p.chart.symm ≫ₕ q.chart) z)
      (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z u) (fderiv ℂ (p.chart.symm ≫ₕ q.chart) z v)=
        packetBeta p z u v :=
  let F := all_residue_transitions 1 p.kind q.kind
  base_packet_overlap p q F.U F.R F.openU F.smoothR F.coords (all_base_compatible 1 p.kind q.kind) z u v hz

#print axioms all_packet_base_compatible
end ThomasYauDeform
