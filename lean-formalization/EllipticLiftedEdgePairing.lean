import EllipticEdgeGlue
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

def innerEdgePoint (c s : ℝ) (i : Fin 3) (t : unitInterval) : OnePoint ℂ :=
  (triangleParam c s (innerEdgeParam i t) : ℂ)

def outerEdgePoint (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) (t : unitInterval) : OnePoint ℂ :=
  (actualBaryHomeo c s hc hs).onePointCongr (outerEdgeParam k t)

theorem innerEdgePoint_cont (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) :
    Continuous (innerEdgePoint c s i) :=
  OnePoint.continuous_coe.comp ((actualBaryHomeo c s hc hs).continuous.comp
    (continuous_subtype_val.comp (innerEdgeHomeo i).continuous))

theorem outerEdgePoint_cont (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3) :
    Continuous (outerEdgePoint c s hc hs k) :=
  (actualBaryHomeo c s hc hs).onePointCongr.continuous.comp (outerEdgeParam_cont k)

theorem innerEdgePoint_mem (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) (t : unitInterval) :
    innerEdgePoint c s i t ∈ actualInnerCompact c s ∩ actualOuterCompact c s i := by
  rw [actualInnerOuterEdge_eq c s hc hs]
  exact ⟨(innerEdgeParam i t : OnePoint (ℝ × ℝ)),⟨innerEdgeParam i t,innerEdgeParam_mem i t,rfl⟩,rfl⟩

theorem outerEdgePoint_mem (c s : ℝ) (hc : 0<c) (hs : s≠0) (i j k : Fin 3)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) (t : unitInterval) :
    outerEdgePoint c s hc hs k t ∈ actualOuterCompact c s i ∩ actualOuterCompact c s j := by
  rw [actualOuterOuterEdge_eq c s hc hs i j k hij hik hjk]
  exact ⟨outerEdgeParam k t,(outerEdgeHomeo k t).property,rfl⟩

theorem innerEdgePoint_regular (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3)
    {t : unitInterval} (ht : t ∈ unitOpen) :
    innerEdgePoint c s i t ∉ compactBranchSet c s := by
  simpa [innerEdgePoint,compactBranchSet] using innerEdgeParam_branch_free c s hc hs i t ht

theorem outerEdgePoint_regular (c s : ℝ) (hc : 0<c) (hs : s≠0) (k : Fin 3)
    {t : unitInterval} (ht : t ∈ unitOpen) :
    outerEdgePoint c s hc hs k t ∉ compactBranchSet c s := by
  change t.val ∈ Ioo (0:ℝ) 1 at ht
  have hz : t.val≠0 := ht.1.ne'
  have hp : 0<t.val⁻¹-1 := sub_pos.mpr ((one_lt_inv₀ ht.1).mpr ht.2)
  simpa [outerEdgePoint,outerEdgeParam,hz,compactBranchSet,actualBaryHomeo] using
    outerRay_branch_free c s hc hs k _ hp

def innerEdgeInput (c s : ℝ) (hc : 0<c) (hs : s≠0) (i : Fin 3) (t : unitInterval) :
    branchTriangle c s :=
  ⟨triangleParam c s (innerEdgeParam i t),triangleParam_mem c s hc hs _ (innerEdgeParam_mem i t).1⟩

theorem inner_edge_lift_pairing (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i : Fin 3) (b : Bool) :
    ∃ d : Bool, ∀ t : unitInterval,
      innerLift c s b (innerEdgeInput c s hc.1 hs i t) =
        exteriorLift c s i d ⟨innerEdgePoint c s i t,(innerEdgePoint_mem c s hc.1 hs i t).2⟩ := by
  let f := innerLift c s b ∘ innerEdgeInput c s hc.1 hs i
  let q : unitInterval → actualOuterCompact c s i :=
    fun t => ⟨innerEdgePoint c s i t,(innerEdgePoint_mem c s hc.1 hs i t).2⟩
  have hf : Continuous f := OnePoint.continuous_coe.comp ((triangleSheet_cont c s hc.1 b).comp
    (((actualBaryHomeo c s hc.1 hs).continuous.comp
    (continuous_subtype_val.comp (innerEdgeHomeo i).continuous)).subtype_mk _))
  have hq : Continuous q := (innerEdgePoint_cont c s hc.1 hs i).subtype_mk _
  obtain ⟨d,hd⟩ := right_exterior_edge_pairing c s i f q hc hs hf hq
    (fun _ => rfl) (fun _ h => innerEdgePoint_regular c s hc.1 hs i h)
  exact ⟨d,fun t => congrFun hd t⟩

theorem outer_edge_lift_pairing (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) (b : Bool) :
    ∃ d : Bool, ∀ t : unitInterval,
      exteriorLift c s i b ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).1⟩ =
        exteriorLift c s j d ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).2⟩ := by
  let p : unitInterval → actualOuterCompact c s i :=
    fun t => ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).1⟩
  let q : unitInterval → actualOuterCompact c s j :=
    fun t => ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).2⟩
  let f := exteriorLift c s i b ∘ p
  have hcont := outerEdgePoint_cont c s hc.1 hs k
  have hf : Continuous f := (exteriorLift_cont c s hc hs i b).comp (hcont.subtype_mk _)
  have hq : Continuous q := hcont.subtype_mk _
  obtain ⟨d,hd⟩ := right_exterior_edge_pairing c s j f q hc hs hf hq
    (fun t => exteriorLift_projection c s i b (p t)) (fun _ h => outerEdgePoint_regular c s hc.1 hs k h)
  exact ⟨d,fun t => congrFun hd t⟩

#print axioms inner_edge_lift_pairing
#print axioms outer_edge_lift_pairing

def edgeMidpoint : unitInterval := ⟨1/2,by norm_num,by norm_num⟩

theorem edgeMidpoint_open : edgeMidpoint ∈ unitOpen := by
  change (1/2:ℝ) ∈ Ioo 0 1
  norm_num

theorem exteriorLift_separated (c s : ℝ) (i : Fin 3) (u : actualOuterCompact c s i)
    (hu : u.val ∉ compactBranchSet c s) (b d : Bool)
    (h : exteriorLift c s i b u = exteriorLift c s i d u) : b=d := by
  have hsep : exteriorLift c s i true u ≠ exteriorLift c s i false u := by
    intro he
    have hm : exteriorLift c s i true u ∈ Set.range (exteriorLift c s i true) ∩ Set.range (exteriorLift c s i false) :=
      ⟨⟨u,rfl⟩,⟨u,he.symm⟩⟩
    rw [exteriorLifts_intersection] at hm
    exact hu ((exteriorLift_projection c s i true u) ▸ hm.2)
  cases b <;> cases d <;> first | rfl | exact False.elim (hsep h) | exact False.elim (hsep h.symm)

theorem innerLift_separated (c s : ℝ) (u : branchTriangle c s)
    (hu : u.val ∉ branchValues c s) (b d : Bool)
    (h : innerLift c s b u = innerLift c s d u) : b=d := by
  have hsep : innerLift c s true u ≠ innerLift c s false u := by
    intro he
    have hy := congrArg (fun z : Scaled c s => z.val.2) (OnePoint.coe_injective he)
    change triangleRoot c s u.val = -triangleRoot c s u.val at hy
    have hz : triangleRoot c s u.val=0 := by linear_combination hy/2
    apply hu
    rw [← scaledQ_zero,← triangleRoot_sq,hz]
    norm_num
  cases b <;> cases d <;> first | rfl | exact False.elim (hsep h) | exact False.elim (hsep h.symm)

theorem inner_edge_lift_equiv (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (i : Fin 3) :
    ∃ e : Bool ≃ Bool, ∀ b : Bool, ∀ t : unitInterval,
      innerLift c s b (innerEdgeInput c s hc.1 hs i t) =
        exteriorLift c s i (e b) ⟨innerEdgePoint c s i t,(innerEdgePoint_mem c s hc.1 hs i t).2⟩ := by
  choose f hf using inner_edge_lift_pairing c s hc hs i
  have hinj : Function.Injective f := by
    intro b d he
    apply innerLift_separated c s (innerEdgeInput c s hc.1 hs i edgeMidpoint)
    · exact innerEdgeParam_branch_free c s hc.1 hs i _ edgeMidpoint_open
    · exact (hf b _).trans (he.symm ▸ (hf d _).symm)
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩

theorem outer_edge_lift_equiv (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (i j k : Fin 3) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∃ e : Bool ≃ Bool, ∀ b : Bool, ∀ t : unitInterval,
      exteriorLift c s i b ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).1⟩ =
        exteriorLift c s j (e b) ⟨outerEdgePoint c s hc.1 hs k t,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk t).2⟩ := by
  choose f hf using outer_edge_lift_pairing c s hc hs i j k hij hik hjk
  have hinj : Function.Injective f := by
    intro b d he
    apply exteriorLift_separated c s i
      ⟨outerEdgePoint c s hc.1 hs k edgeMidpoint,(outerEdgePoint_mem c s hc.1 hs i j k hij hik hjk _).1⟩
      (outerEdgePoint_regular c s hc.1 hs k edgeMidpoint_open)
    exact (hf b _).trans (he.symm ▸ (hf d _).symm)
  exact ⟨Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩,hf⟩

#print axioms inner_edge_lift_equiv
#print axioms outer_edge_lift_equiv
end ThomasYauInner
