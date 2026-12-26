import K3ResidueAllOverlaps
noncomputable section
open scoped ContDiff Topology
open Set Filter Function Topology ThomasYauK3IFT ThomasYauAtlas
namespace ThomasYauResidueTransition

def scaleKind (k : ℂ) : Kind→ℂ
  | .W => k
  | .Y => -k
  | .IW => Complex.I*k
  | .IY => -Complex.I*k

theorem omega_represent (k : ℂ) (i : Kind) (p n v w : E)
    (hp : equation i p=0) (hn : dEq i p n=1) (hv : dEq i p v=0) (hw : dEq i p w=0) :
    omega k i p v w=scaleKind k i*vol n v w := by
  cases i
  · exact congrArg (fun x=>k*x) (W_represent p n v w hp hn hv hw)
  · exact congrArg (fun x=>-k*x) (Y_represent p n v w hp hn hv hw)
  · exact congrArg (fun x=>Complex.I*k*x) (W_represent p n v w hp hn hv hw)
  · exact congrArg (fun x=> -Complex.I*k*x) (Y_represent p n v w hp hn hv hw)

theorem dEq_smooth (i : Kind) (v : E) : ContDiff ℂ ∞ (fun p=>dEq i p v) := by
  cases i <;> simp only [dEq,dW_row,dY_row,row] <;> fun_prop

theorem vol_smooth : ContDiff ℂ ∞ (fun p : E×E×E=>vol p.1 p.2.1 p.2.2) := by
  unfold vol; fun_prop

theorem packetOmega_smooth (k : ℂ) (p : Packet) (u v : H) :
    ContDiffOn ℂ ∞ (fun z=>packetOmega k p z u v) p.B := by
  intro z hz
  let n₀ := normal (dEq p.kind (p.ι z))
  have hn : dEq p.kind (p.ι z) n₀=1 :=
    normal_range _ (dEq_regular p.kind _ (p.backward z hz).2.1)
  have hι := p.smoothι.contDiffAt (p.openB.mem_nhds hz)
  let g : H→ℂ := fun x=>dEq p.kind (p.ι x) n₀
  have hg : ContDiffAt ℂ ∞ g z := (dEq_smooth p.kind n₀).contDiffAt.comp z hι
  have hg0 : g z≠0 := by change dEq p.kind (p.ι z) n₀≠0; rw [hn]; exact one_ne_zero
  let n : H→E := fun x=>(g x)⁻¹ • n₀
  have hs : ContDiffAt ℂ ∞ n z := (hg.inv hg0).smul contDiffAt_const
  have hd : ContDiffAt ℂ ∞ (fderiv ℂ p.ι) z := hι.fderiv_right (by simp)
  have hu := hd.clm_apply (contDiffAt_const (c:=u))
  have hv := hd.clm_apply (contDiffAt_const (c:=v))
  have hvol₀ : ContDiffAt ℂ ∞ (fun x=>vol (n x) (fderiv ℂ p.ι x u) (fderiv ℂ p.ι x v)) z :=
    vol_smooth.contDiffAt.comp z (hs.prodMk (hu.prodMk hv))
  have hvol : ContDiffAt ℂ ∞ (fun x=>scaleKind k p.kind*vol (n x) (fderiv ℂ p.ι x u) (fderiv ℂ p.ι x v)) z :=
    contDiffAt_const.mul hvol₀
  have hgn : ∀ᶠ x in 𝓝 z, g x≠0 :=
    hg.continuousAt.eventually_ne hg0
  have he : (fun x=>packetOmega k p x u v) =ᶠ[𝓝 z]
      (fun x=>scaleKind k p.kind*vol (n x) (fderiv ℂ p.ι x u) (fderiv ℂ p.ι x v)) := by
    filter_upwards [p.openB.mem_nhds hz,hgn] with x hx hgx
    have hnx : dEq p.kind (p.ι x) (n x)=1 := by
      change dEq p.kind (p.ι x) ((g x)⁻¹ • n₀)=1
      rw [map_smul]
      exact inv_mul_cancel₀ hgx
    exact omega_represent k p.kind _ _ _ _ (p.backward x hx).2.1 hnx
      (packet_tangent p x hx u) (packet_tangent p x hx v)
  exact (hvol.congr_of_eventuallyEq he).contDiffWithinAt

#print axioms packetOmega_smooth
end ThomasYauResidueTransition
