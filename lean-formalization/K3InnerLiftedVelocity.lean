import K3WideCoreVelocity
import K3JointDerivativeSplit
import K3ChartLocalInvariance
open scoped Topology ContDiff
open Set Filter Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauCuspChart
noncomputable section
namespace ThomasYauPrimitive

theorem innerJointGraph_fderiv (c : ℝ) (C : PrimitiveChart c) (s : ℝ) (z : C.target) (v : ℂ) :
    fderiv ℝ (innerJointGraph C) (s,z.val) (1,v)=
      scaleChartVelocity s C z+scaleChartTangent s C z v := by
  have hp : (s,z.val)∈innerJointDomain C := ⟨mem_univ _,z.property⟩
  have hO : IsOpen (innerJointDomain C) := isOpen_univ.prod C.target_open
  have hD := ((innerJointGraph_smooth C (s,z.val) hp).contDiffAt (hO.mem_nhds hp)).differentiableAt (by simp)
  rw [jointDerivative_split _ s z.val v hD]
  have ht := scaleChartVelocity_actual s C z
  have ht' : HasDerivAt (fun t : ℝ=> innerJointGraph C (t,z.val)) (scaleChartVelocity s C z) s := by
    convert ht using 1
    funext t
    exact (core_graph_scaled c t C z).symm
  have hz := (scaleChartTangent_actual s C z).complexToReal_fderiv'
  rw [ht'.deriv,show fderiv ℝ (fun w : ℂ=>innerJointGraph C (s,w)) z.val=_
    from hz.fderiv]
  congr 1
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,ContinuousLinearMap.smulRight_apply,
    Complex.reCLM_apply,Complex.imCLM_apply,scaleChartTangent]
  apply Prod.ext
  · change (v.re:ℂ)*((s:ℂ)^2*C.dx z)+Complex.I*((v.im:ℂ)*((s:ℂ)^2*C.dx z))=((s:ℂ)^2*C.dx z)*v
    calc
      _ = ((s:ℂ)^2*C.dx z)*((v.re:ℂ)+(v.im:ℂ)*Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]
  · change (v.re:ℂ)*((s:ℂ)^3*C.dy z)+Complex.I*((v.im:ℂ)*((s:ℂ)^3*C.dy z))=((s:ℂ)^3*C.dy z)*v
    calc
      _ = ((s:ℂ)^3*C.dy z)*((v.re:ℂ)+(v.im:ℂ)*Complex.I) := by ring
      _ = _ := by rw [Complex.re_add_im]

theorem primitiveChart_dy_smooth {c : ℝ} (C : PrimitiveChart c) :
    ContDiffOn ℝ ∞ C.dy C.target := by
  have h : DifferentiableOn ℂ C.Y C.target :=
    fun z hz => (C.dY z hz).differentiableAt.differentiableWithinAt
  have hd := (contDiffOn_infty_iff_deriv_of_isOpen C.target_open).mp (h.contDiffOn C.target_open)
  exact (hd.2.restrict_scalars ℝ).congr (fun z hz=>(C.dY z hz).deriv.symm)

def innerLiftDomain {c : ℝ} (C : PrimitiveChart c) (a l u : ℝ) (useX : Bool) : Set (ℝ × ℂ) :=
  {p | p.1∈Ioo l u ∧ p.2∈C.target ∧ ‖(innerJointGraph C p).1‖<a ∧
    (if useX then C.dx p.2 else C.dy p.2)≠0}

def innerLiftVelocity {c : ℝ} (C : PrimitiveChart c) (V : ℝ × P→P) (useX : Bool) (p : ℝ × ℂ) : ℂ :=
  if useX then ((V (p.1,innerJointGraph C p)).1-(scaleChartVelocity p.1 C p.2).1)/((p.1:ℂ)^2*C.dx p.2)
  else ((V (p.1,innerJointGraph C p)).2-(scaleChartVelocity p.1 C p.2).2)/((p.1:ℂ)^3*C.dy p.2)

theorem innerLiftDomain_open {c : ℝ} (C : PrimitiveChart c) (a l u : ℝ) (useX : Bool) :
    IsOpen (innerLiftDomain C a l u useX) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  have hdom : p∈innerJointDomain C := ⟨mem_univ _,hp.2.1⟩
  have hO : IsOpen (innerJointDomain C) := isOpen_univ.prod C.target_open
  have hD := ((innerJointGraph_smooth C).continuousOn.continuousAt (hO.mem_nhds hdom))
  have hx : ContinuousAt (fun q : ℝ × ℂ=>‖(innerJointGraph C q).1‖) p := (continuous_fst.continuousAt.comp hD).norm
  have hd : ContinuousAt (fun q : ℝ × ℂ=>if useX then C.dx q.2 else C.dy q.2) p := by
    cases useX
    · exact ((primitiveChart_dy_smooth C).continuousOn.continuousAt (C.target_open.mem_nhds hp.2.1)).comp continuous_snd.continuousAt
    · exact ((primitiveChart_dx_smooth C).continuousOn.continuousAt (C.target_open.mem_nhds hp.2.1)).comp continuous_snd.continuousAt
  filter_upwards [continuous_fst.continuousAt.tendsto (isOpen_Ioo.mem_nhds hp.1),
    continuous_snd.continuousAt.tendsto (C.target_open.mem_nhds hp.2.1),
    hx.tendsto (Iio_mem_nhds hp.2.2.1),hd.tendsto (isOpen_ne.mem_nhds hp.2.2.2)] with q hq hqz hqx hqd
  exact ⟨hq,hqz,hqx,hqd⟩

theorem innerLiftVelocity_smooth {c : ℝ} (C : PrimitiveChart c) (V : ℝ × P→P)
    (hV : ContDiff ℝ ∞ V) (a l u : ℝ) (hl : 0<l) (useX : Bool) :
    ContDiffOn ℝ ∞ (innerLiftVelocity C V useX) (innerLiftDomain C a l u useX) := by
  let D := innerLiftDomain C a l u useX
  have hD : D⊆innerJointDomain C := fun _ hp=>⟨mem_univ _,hp.2.1⟩
  have hG := (innerJointGraph_smooth C).mono hD
  have hfield := hV.comp_contDiffOn (contDiff_fst.contDiffOn.prodMk hG)
  have hs : ContDiff ℝ ∞ (fun p : ℝ × ℂ=>(p.1:ℂ)) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have hx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>C.X p.2) D :=
    (primitiveChart_X_smooth C).comp contDiff_snd.contDiffOn (fun _ hp=>hp.2.1)
  have hy : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>C.Y p.2) D :=
    (primitiveChart_Y_smooth C).comp contDiff_snd.contDiffOn (fun _ hp=>hp.2.1)
  have hdx : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>C.dx p.2) D :=
    (primitiveChart_dx_smooth C).comp contDiff_snd.contDiffOn (fun _ hp=>hp.2.1)
  have hdy : ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>C.dy p.2) D :=
    (primitiveChart_dy_smooth C).comp contDiff_snd.contDiffOn (fun _ hp=>hp.2.1)
  have hn (p : ℝ × ℂ) (hp : p∈D) : (p.1:ℂ)≠0 := by exact_mod_cast (hl.trans hp.1.1).ne'
  cases useX
  · have hv := (contDiff_snd.comp_contDiffOn hfield).sub (((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℂ=>(3:ℂ)) D).mul (hs.pow 2).contDiffOn).mul hy)
    have hd := (hs.pow 3).contDiffOn.mul hdy
    change ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>((V (p.1,innerJointGraph C p)).2-(3:ℂ)*(p.1:ℂ)^2*C.Y p.2)/((p.1:ℂ)^3*C.dy p.2)) D
    simpa only [div_eq_mul_inv] using hv.mul (hd.inv (fun p hp=>mul_ne_zero (pow_ne_zero 3 (hn p hp)) (show C.dy p.2≠0 from hp.2.2.2)))
  · have hv := (contDiff_fst.comp_contDiffOn hfield).sub (((contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : ℝ × ℂ=>(2:ℂ)) D).mul hs.contDiffOn).mul hx)
    have hd := (hs.pow 2).contDiffOn.mul hdx
    change ContDiffOn ℝ ∞ (fun p : ℝ × ℂ=>((V (p.1,innerJointGraph C p)).1-(2:ℂ)*(p.1:ℂ)*C.X p.2)/((p.1:ℂ)^2*C.dx p.2)) D
    simpa only [div_eq_mul_inv] using hv.mul (hd.inv (fun p hp=>mul_ne_zero (pow_ne_zero 2 (hn p hp)) (show C.dx p.2≠0 from hp.2.2.2)))

#print axioms innerJointGraph_fderiv
#print axioms innerLiftVelocity_smooth
end ThomasYauPrimitive
