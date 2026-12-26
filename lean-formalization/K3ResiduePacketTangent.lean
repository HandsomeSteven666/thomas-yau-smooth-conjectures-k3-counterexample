import K3ActualResidueAtlasGlue
import K3ResidueNondegenerate
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas
namespace ThomasYauResidueTransition

theorem dEq_deriv (k : Kind) (p : E) : HasFDerivAt (equation k) (dEq k p) p := by
  cases k
  exact derivativeW _
  exact derivativeY _
  exact derivativeW _
  exact derivativeY _

theorem dEq_regular (k : Kind) (p : E) (hp : equation k p=0) :
    LinearMap.range (dEq k p).toLinearMap=⊤ := by
  cases k
  exact W_regular _ hp
  exact Y_regular _ hp
  exact W_regular _ hp
  exact Y_regular _ hp

theorem packet_tangent (p : Packet) (z : H) (hz : z∈p.B) (v : H) :
    dEq p.kind (p.ι z) (fderiv ℂ p.ι z v)=0 := by
  have hi := (p.smoothι.contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have h := (dEq_deriv p.kind (p.ι z)).comp z hi.hasFDerivAt
  have he : (equation p.kind ∘ p.ι) =ᶠ[𝓝 z] (fun _=>0) := by
    filter_upwards [p.openB.mem_nhds hz] with y hy
    exact (p.backward y hy).2.1
  have hzero := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_const (0:ℂ) z)
  exact congrArg (fun L : H→L[ℂ]ℂ=>L v) hzero

theorem packet_immersion (p : Packet) (z : H) (hz : z∈p.B) :
    Injective (fderiv ℂ p.ι z) := by
  have hi := (p.smoothι.contDiffAt (p.openB.mem_nhds hz)).differentiableAt (by simp)
  have hψ := (p.smoothψ.differentiable (by simp)).differentiableAt (x:=p.ι z)
  have h := hψ.hasFDerivAt.comp z hi.hasFDerivAt
  have he : (p.ψ ∘ p.ι) =ᶠ[𝓝 z] id := by
    filter_upwards [p.openB.mem_nhds hz] with y hy
    exact (p.backward y hy).2.2
  have hid := (h.congr_of_eventuallyEq he.symm).unique (hasFDerivAt_id z)
  intro v w hvw
  have h1 := congrArg (fun L : H→L[ℂ]H=>L v) hid
  have h2 := congrArg (fun L : H→L[ℂ]H=>L w) hid
  change fderiv ℂ p.ψ (p.ι z) (fderiv ℂ p.ι z v)=v at h1
  change fderiv ℂ p.ψ (p.ι z) (fderiv ℂ p.ι z w)=w at h2
  rw [←h1,←h2,hvw]

theorem packet_tangent_onto (p : Packet) (z : H) (hz : z∈p.B)
    (v : E) (hv : dEq p.kind (p.ι z) v=0) :
    ∃ w : H, fderiv ℂ p.ι z w=v := by
  let D := dEq p.kind (p.ι z)
  let L := fderiv ℂ p.ι z
  let M : H→ₗ[ℂ] LinearMap.ker D.toLinearMap :=
    L.toLinearMap.codRestrict _ (fun w=>packet_tangent p z hz w)
  have hM : Injective M := fun a b hh=>packet_immersion p z hz (congrArg Subtype.val hh)
  have hd : Module.finrank ℂ H=Module.finrank ℂ (LinearMap.ker D.toLinearMap) := by
    rw [ker_dim_two _ (dEq_regular p.kind _ (p.backward z hz).2.1)]
    simp [H,Module.finrank_prod]
  obtain ⟨w,hw⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hM ⟨v,hv⟩
  exact ⟨w,congrArg Subtype.val hw⟩

def packetOmega (k : ℂ) (p : Packet) (z u v : H) : ℂ :=
    omega k p.kind (p.ι z) (fderiv ℂ p.ι z u) (fderiv ℂ p.ι z v)

theorem omega_real_nondegenerate (k : ℂ) (hk : k≠0) (i : Kind) (p v : E)
    (hp : equation i p=0) (hv : dEq i p v=0) (hv0 : v≠0) :
    ∃ w, dEq i p w=0 ∧ (omega k i p v w).re≠0 := by
  cases i
  · exact W_real_nondegenerate k hk p v hp hv hv0
  · exact Y_real_nondegenerate (-k) (neg_ne_zero.mpr hk) p v hp hv hv0
  · exact W_real_nondegenerate (Complex.I*k) (mul_ne_zero Complex.I_ne_zero hk) p v hp hv hv0
  · exact Y_real_nondegenerate (-Complex.I*k) (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hk) p v hp hv hv0

theorem packet_real_nondegenerate (k : ℂ) (hk : k≠0) (p : Packet) (z v : H)
    (hz : z∈p.B) (hv : v≠0) :
    ∃ w : H, (packetOmega k p z v w).re≠0 := by
  have hv0 : fderiv ℂ p.ι z v≠0 := by
    intro h
    apply hv
    apply packet_immersion p z hz
    rwa [map_zero]
  obtain ⟨w,hw,hn⟩ := omega_real_nondegenerate k hk p.kind (p.ι z) (fderiv ℂ p.ι z v)
    (p.backward z hz).2.1 (packet_tangent p z hz v) hv0
  obtain ⟨u,hu⟩ := packet_tangent_onto p z hz w hw
  exact ⟨u,by simpa [packetOmega,hu] using hn⟩

#print axioms packet_tangent
#print axioms packet_immersion
#print axioms packet_tangent_onto
#print axioms packet_real_nondegenerate
end ThomasYauResidueTransition
