import Mathlib.Topology.Piecewise
import Mathlib.Topology.Separation.Regular
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic

noncomputable section
namespace ThomasYauCompact
abbrev Fiber := ℂ × ℂ × ℂ
abbrev C4 := ℂ × Fiber

def b (side : Bool) (t : ℂ) : ℂ := if side then 1-t^12 else t^12-1
def eqn (b : ℂ) (p : Fiber) : ℂ := p.2.1^2*p.2.2-p.1^3-b*p.2.2^3
def chartSet (side : Bool) : Set C4 :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 ∧ eqn (b side p.1) p.2 = 0}
abbrev Chart (side : Bool) := chartSet side

theorem continuous_b (side : Bool) : Continuous (b side) := by
  cases side
  · change Continuous (fun t : ℂ => t^12-1); fun_prop
  · change Continuous (fun t : ℂ => 1-t^12); fun_prop

theorem continuous_eqn (side : Bool) :
    Continuous (fun p : C4 => eqn (b side p.1) p.2) := by
  unfold eqn
  have hb := (continuous_b side).comp (continuous_fst : Continuous (Prod.fst : C4 → ℂ))
  fun_prop

theorem chartClosed (side : Bool) : IsClosed (chartSet side) := by
  exact (isClosed_le continuous_fst.norm continuous_const).inter
    ((isClosed_eq continuous_snd.norm continuous_const).inter
    (isClosed_eq (continuous_eqn side) continuous_const))

theorem chartCompact (side : Bool) : IsCompact (chartSet side) := by
  apply (isCompact_closedBall (0:C4) 1).of_isClosed_subset (chartClosed side)
  intro p hp
  change ‖p.1‖ ≤ 1 ∧ ‖p.2‖ = 1 ∧ _ at hp
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le hp.1 hp.2.1.le

instance (side : Bool) : CompactSpace (Chart side) :=
  isCompact_iff_compactSpace.mp (chartCompact side)

def scale (u : ℂ) (p : Fiber) : Fiber := (u*p.1,u*p.2.1,u*p.2.2)
def trans (t : ℂ) (p : Fiber) : Fiber := (t⁻¹^4*p.1,t⁻¹^6*p.2.1,p.2.2)

theorem homogeneous (u b : ℂ) (p : Fiber) : eqn b (scale u p)=u^3*eqn b p := by
  simp [eqn,scale]; ring

theorem scale_norm (u : ℂ) (p : Fiber) : ‖scale u p‖=‖u‖*‖p‖ := by
  simp only [scale,Prod.norm_def,norm_mul]
  rw [mul_max_of_nonneg _ _ (norm_nonneg u),mul_max_of_nonneg _ _ (norm_nonneg u)]

theorem normalizes (p : Fiber) (hp : p ≠ 0) :
    ∃ u : ℂ, u ≠ 0 ∧ ‖scale u p‖=1 := by
  refine ⟨(‖p‖:ℂ)⁻¹, inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hp), ?_⟩
  rw [scale_norm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)

theorem trans_norm (t : ℂ) (ht : ‖t‖=1) (p : Fiber) : ‖trans t p‖=‖p‖ := by
  simp [trans,Prod.norm_def,norm_mul,norm_pow,norm_inv,ht]

theorem trans_involution (t : ℂ) (ht : t ≠ 0) (p : Fiber) :
    trans t⁻¹ (trans t p)=p := by
  rcases p with ⟨x,y,w⟩
  simp [trans]
  constructor <;> field_simp

theorem trans_eqn (t : ℂ) (ht : t ≠ 0) (p : Fiber) :
    eqn (b true t⁻¹) (trans t p)=t⁻¹^12 * eqn (b false t) p := by
  simp [eqn,b,trans]
  field_simp
  <;> ring

abbrev AllCharts := Chart false ⊕ Chart true
instance : CompactSpace AllCharts := by unfold AllCharts; infer_instance

def base : AllCharts → ℂ
  | Sum.inl p => p.val.1
  | Sum.inr p => p.val.1
def fiber : AllCharts → Fiber
  | Sum.inl p => p.val.2
  | Sum.inr p => p.val.2
def side : AllCharts → Bool
  | Sum.inl _ => false
  | Sum.inr _ => true

def glue (p q : AllCharts) : Prop :=
  (side p=side q ∧ base p=base q ∧ ∃ u : ℂ, ‖u‖=1 ∧ fiber q=scale u (fiber p)) ∨
  (side p=false ∧ side q=true ∧ ‖base p‖=1 ∧ base q=(base p)⁻¹ ∧
     ∃ u : ℂ, ‖u‖=1 ∧ fiber q=scale u (trans (base p) (fiber p)))
abbrev Model := Quot glue
instance : CompactSpace Model := by unfold Model; infer_instance

theorem actual_gluing (p : Chart false) (hp : ‖p.val.1‖=1) :
    ∃ q : Chart true, q.val.1 = p.val.1⁻¹ ∧ q.val.2=trans p.val.1 p.val.2 ∧
    (Quot.mk glue (Sum.inl p) : Model)=Quot.mk glue (Sum.inr q) := by
  have ht : p.val.1 ≠ 0 := by intro h; rw [h,norm_zero] at hp; norm_num at hp
  have h := p.property
  change ‖p.val.1‖ ≤ 1 ∧ ‖p.val.2‖ = 1 ∧ eqn (b false p.val.1) p.val.2=0 at h
  let q : Chart true := ⟨(p.val.1⁻¹,trans p.val.1 p.val.2), by
    change ‖p.val.1⁻¹‖≤1 ∧ ‖trans p.val.1 p.val.2‖=1 ∧ _
    rw [norm_inv,hp,inv_one,trans_norm _ hp,trans_eqn _ ht,h.2.1,h.2.2,mul_zero]
    exact ⟨le_rfl,rfl,rfl⟩⟩
  refine ⟨q,rfl,rfl,Quot.sound (Or.inr ⟨rfl,rfl,hp,rfl,1,by simp,?_⟩)⟩
  simp [q,fiber,base,scale]

#print axioms chartCompact
#print axioms actual_gluing
#print axioms normalizes
#print axioms trans_eqn
end ThomasYauCompact

namespace ThomasYauCompact

def weight (t : ℂ) (p : Fiber) : Fiber := (t^4*p.1,t^6*p.2.1,p.2.2)
@[simp] theorem scale_one (p : Fiber) : scale 1 p=p := by rcases p with ⟨x,y,w⟩; simp [scale]
theorem scale_comp (v u : ℂ) (p : Fiber) : scale v (scale u p)=scale (v*u) p := by
  simp [scale,mul_assoc]
theorem weight_scale (t u : ℂ) (p : Fiber) : weight t (scale u p)=scale u (weight t p) := by
  simp [weight,scale,mul_left_comm]
theorem weight_comp (t s : ℂ) (p : Fiber) : weight t (weight s p)=weight (t*s) p := by
  simp [weight,mul_pow,mul_assoc]
@[simp] theorem weight_one (p : Fiber) : weight 1 p=p := by rcases p with ⟨x,y,w⟩; simp [weight]

def adj (p q : AllCharts) : Fiber :=
  if side p=side q then fiber p else weight (base q) (fiber p)
def baseRel (p q : AllCharts) : Prop :=
  if side p=side q then base p=base q
  else ‖base p‖=1 ∧ ‖base q‖=1 ∧ base q * base p=1
def rel (p q : AllCharts) : Prop :=
  baseRel p q ∧ ∃ u : ℂ, ‖u‖=1 ∧ fiber q=scale u (adj p q)

theorem rel_refl (p : AllCharts) : rel p p := by
  refine ⟨by simp [baseRel],1,by simp,?_⟩
  simp [adj]

theorem rel_symm {p q : AllCharts} (h : rel p q) : rel q p := by
  obtain ⟨hb,u,hu,hf⟩ := h
  have hu0 : u ≠ 0 := by intro he; rw [he,norm_zero] at hu; norm_num at hu
  by_cases hs : side p=side q
  · simp [baseRel,hs] at hb
    refine ⟨by simp [baseRel,hs.symm,hb.symm],u⁻¹,by simp [norm_inv,hu],?_⟩
    rw [adj,if_pos hs.symm,hf,adj,if_pos hs,scale_comp,inv_mul_cancel₀ hu0,scale_one]
  · have hs' := Ne.symm hs
    simp [baseRel,hs] at hb
    refine ⟨by simp [baseRel,hs',hb.1,hb.2.1,mul_comm (base p),hb.2.2],u⁻¹,by simp [norm_inv,hu],?_⟩
    rw [adj,if_neg hs',hf,adj,if_neg hs,weight_scale,weight_comp,
      mul_comm (base p),hb.2.2,weight_one,scale_comp,inv_mul_cancel₀ hu0,scale_one]

theorem rel_trans {p q r : AllCharts} (h : rel p q) (k : rel q r) : rel p r := by
  obtain ⟨hb,u,hu,hf⟩ := h
  obtain ⟨hc,v,hv,hg⟩ := k
  refine ⟨?_,v*u,by simp [norm_mul,hu,hv],?_⟩
  · by_cases a : side p=side q <;> by_cases b : side q=side r
    · have c := a.trans b
      simp [baseRel,a,b,c] at *
      exact hb.trans hc
    · have c : side p≠side r := by exact fun h => b (a.symm.trans h)
      simp [baseRel,a,b,c] at *
      simpa [hb] using hc
    · have c : side p≠side r := by exact fun h => a (h.trans b.symm)
      simp [baseRel,a,b,c] at *
      simpa [hc] using hb
    · have c : side p=side r := by
        cases hp : side p <;> cases hq : side q <;> cases hr : side r <;> simp_all
      simp only [baseRel,if_neg a,if_neg b,if_pos c] at hb hc ⊢
      calc
        base p = base p * 1 := by ring
        _ = base p * (base r * base q) := by rw [hc.2.2]
        _ = base r * (base q * base p) := by ring
        _ = base r := by rw [hb.2.2,mul_one]
  · rw [hg]
    by_cases a : side p=side q <;> by_cases b : side q=side r
    · have c := a.trans b
      simp [adj,a,b,c,hf,scale_comp]
    · have c : side p≠side r := fun h => b (a.symm.trans h)
      simp [adj,a,b,c,hf,weight_scale,scale_comp]
    · have c : side p≠side r := fun h => a (h.trans b.symm)
      have he : base q=base r := by simpa [baseRel,b] using hc
      simp [adj,a,b,c,hf,he,scale_comp]
    · have c : side p=side r := by
        cases hp : side p <;> cases hq : side q <;> cases hr : side r <;> simp_all
      have he : base r*base q=1 := (by simpa [baseRel,b] using hc : ‖base q‖=1 ∧ ‖base r‖=1 ∧ base r * base q=1).2.2
      rw [adj,if_neg b,hf,adj,if_neg a,weight_scale,weight_comp,he,weight_one,scale_comp,adj,if_pos c]

#print axioms rel_refl
#print axioms rel_symm
#print axioms rel_trans
end ThomasYauCompact

namespace ThomasYauCompact

def modelSetoid : Setoid AllCharts := ⟨rel, rel_refl, rel_symm, rel_trans⟩
theorem glue_rel {p q : AllCharts} (h : glue p q) : rel p q := by
  rcases h with ⟨hs,hb,u,hu,hf⟩ | ⟨hp,hq,hn,hb,u,hu,hf⟩
  · exact ⟨by simp [baseRel,hs,hb],u,hu,by simpa [adj,hs] using hf⟩
  · have hs : side p≠side q := by simp [hp,hq]
    have hn0 : base p≠0 := by intro he; rw [he,norm_zero] at hn; norm_num at hn
    refine ⟨?_,u,hu,?_⟩
    · simp [baseRel,hs,hn,hb,norm_inv,inv_mul_cancel₀ hn0]
    · simpa [adj,hs,hb,weight,trans] using hf

theorem rel_glue_or_reverse {p q : AllCharts} (h : rel p q) :
    glue p q ∨ glue q p := by
  obtain ⟨hb,u,hu,hf⟩ := h
  by_cases hs : side p=side q
  · exact Or.inl (Or.inl ⟨hs,by simpa [baseRel,hs] using hb,u,hu,by simpa [adj,hs] using hf⟩)
  · by_cases hp : side p=false
    · have hq : side q=true := by cases he : side q <;> simp_all
      obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs] using hb :
        ‖base p‖=1 ∧ ‖base q‖=1 ∧ base q*base p=1)
      have hn0 : base p ≠ 0 := by intro he; rw [he,norm_zero] at hn; norm_num at hn
      have he : base q = (base p)⁻¹ := by rw [← one_div]; exact (eq_div_iff hn0).2 hm
      exact Or.inl (Or.inr ⟨hp,hq,hn,he,u,hu,by simpa [adj,hs,he,trans,weight] using hf⟩)
    · have hq : side q=false := by cases he : side p <;> cases hh : side q <;> simp_all
      have hp' : side p=true := by cases he : side p <;> simp_all
      obtain ⟨hb',v,hv,hf'⟩ := rel_symm (show rel p q from ⟨hb,u,hu,hf⟩)
      obtain ⟨hn,hnp,hm⟩ := (by simpa [baseRel,Ne.symm hs] using hb' :
        ‖base q‖=1 ∧ ‖base p‖=1 ∧ base p*base q=1)
      have hn0 : base q ≠ 0 := by intro he; rw [he,norm_zero] at hn; norm_num at hn
      have he : base p=(base q)⁻¹ := by rw [← one_div]; exact (eq_div_iff hn0).2 hm
      exact Or.inr (Or.inr ⟨hq,hp',hn,he,v,hv,by simpa [adj,Ne.symm hs,he,trans,weight] using hf'⟩)

theorem rel_iff_model_eq (p q : AllCharts) : rel p q ↔
    (Quot.mk glue p : Model)=Quot.mk glue q := by
  constructor
  · intro h
    rcases rel_glue_or_reverse h with hg|hg
    · exact Quot.sound hg
    · exact (Quot.sound hg).symm
  · intro h
    have hmap : Quot.lift (fun p => Quotient.mk modelSetoid p)
      (fun p q h => Quotient.sound (glue_rel h)) (Quot.mk glue p) =
      Quot.lift (fun p => Quotient.mk modelSetoid p)
      (fun p q h => Quotient.sound (glue_rel h)) (Quot.mk glue q) := congrArg _ h
    exact Quotient.exact hmap

theorem cont_base : Continuous base := by
  apply continuous_sum_dom.mpr
  exact ⟨continuous_fst.comp continuous_subtype_val,continuous_fst.comp continuous_subtype_val⟩
theorem cont_fiber : Continuous fiber := by
  apply continuous_sum_dom.mpr
  exact ⟨continuous_snd.comp continuous_subtype_val,continuous_snd.comp continuous_subtype_val⟩
theorem cont_side : Continuous side := by
  exact continuous_sum_dom.mpr ⟨continuous_const,continuous_const⟩

abbrev Phase := {u : ℂ // ‖u‖=1}
instance : CompactSpace Phase := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0:ℂ) 1).of_isClosed_subset
  · exact isClosed_eq continuous_norm continuous_const
  · intro u hu; rw [Metric.mem_closedBall,dist_zero_right,hu]

abbrev Witness := (AllCharts × AllCharts) × Phase
def sameWitness : Set Witness :=
  {w | side w.1.1 = side w.1.2 ∧ base w.1.1=base w.1.2 ∧
    fiber w.1.2=scale w.2.val (fiber w.1.1)}
def crossWitness : Set Witness :=
  {w | side w.1.1 ≠ side w.1.2 ∧ ‖base w.1.1‖=1 ∧ ‖base w.1.2‖=1 ∧
    base w.1.2*base w.1.1=1 ∧
    fiber w.1.2=scale w.2.val (weight (base w.1.2) (fiber w.1.1))}
theorem witnessClosed : IsClosed (sameWitness ∪ crossWitness) := by
  have s₁ := cont_side.comp (continuous_fst.comp continuous_fst : Continuous (fun w : Witness => w.1.1))
  have s₂ := cont_side.comp (continuous_snd.comp continuous_fst : Continuous (fun w : Witness => w.1.2))
  have b₁ := cont_base.comp (continuous_fst.comp continuous_fst : Continuous (fun w : Witness => w.1.1))
  have b₂ := cont_base.comp (continuous_snd.comp continuous_fst : Continuous (fun w : Witness => w.1.2))
  have f₁ := cont_fiber.comp (continuous_fst.comp continuous_fst : Continuous (fun w : Witness => w.1.1))
  have f₂ := cont_fiber.comp (continuous_snd.comp continuous_fst : Continuous (fun w : Witness => w.1.2))
  have u := (continuous_subtype_val : Continuous (Subtype.val : Phase → ℂ)).comp
    (continuous_snd : Continuous (fun w : Witness => w.2))
  have cs : Continuous (fun w : Witness => scale w.2.val (fiber w.1.1)) := by unfold scale; fun_prop
  have ct : Continuous (fun w : Witness => scale w.2.val (weight (base w.1.2) (fiber w.1.1))) := by unfold scale weight; fun_prop
  have cne : IsClosed {w : Witness | side w.1.1 ≠ side w.1.2} := by
    exact (isClosed_discrete {p : Bool × Bool | p.1 ≠ p.2}).preimage (s₁.prod_mk s₂)
  exact ((isClosed_eq s₁ s₂).inter ((isClosed_eq b₁ b₂).inter (isClosed_eq f₂ cs))).union
    (cne.inter ((isClosed_eq b₁.norm continuous_const).inter ((isClosed_eq b₂.norm continuous_const).inter
      ((isClosed_eq (b₂.mul b₁) continuous_const).inter (isClosed_eq f₂ ct)))))

theorem relClosed : IsClosed {pq : AllCharts × AllCharts | rel pq.1 pq.2} := by
  have h : Prod.fst '' (sameWitness ∪ crossWitness) = {pq : AllCharts × AllCharts | rel pq.1 pq.2} := by
    ext pq
    constructor
    · rintro ⟨⟨⟨p,q⟩,u⟩,hw,rfl⟩
      rcases hw with ⟨hs,hb,hf⟩|⟨hs,hn,hnq,hm,hf⟩
      · exact ⟨by simp [baseRel,hs,hb],u.val,u.property,by simpa [adj,hs] using hf⟩
      · exact ⟨by simp [baseRel,hs,hn,hnq,hm],u.val,u.property,by simpa [adj,hs] using hf⟩
    · rintro ⟨hb,u,hu,hf⟩
      refine ⟨(pq,⟨u,hu⟩),?_,rfl⟩
      by_cases hs : side pq.1=side pq.2
      · exact Or.inl ⟨hs,by simpa [baseRel,hs] using hb,by simpa [adj,hs] using hf⟩
      · obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs] using hb :
          ‖base pq.1‖=1 ∧ ‖base pq.2‖=1 ∧ base pq.2*base pq.1=1)
        exact Or.inr ⟨hs,hn,hnq,hm,by simpa [adj,hs] using hf⟩
  rw [← h]
  exact (witnessClosed.isCompact.image continuous_fst).isClosed

#print axioms rel_iff_model_eq
#print axioms relClosed
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology

theorem closed_quotient_of_closed_kernel {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsQuotientMap f) (hk : IsClosed {p : X × X | f p.1=f p.2}) :
    IsClosedMap f := by
  intro s hs
  apply hf.isClosed_preimage.mp
  have he : f ⁻¹' (f '' s) = Prod.fst '' ({p : X × X | f p.1=f p.2} ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      exact ⟨(x,y),⟨he.symm,hy⟩,rfl⟩
    · rintro ⟨⟨z,y⟩,⟨he,hy⟩,rfl⟩
      exact ⟨y,hy,he.symm⟩
  rw [he]
  exact ((hk.inter (hs.preimage continuous_snd)).isCompact.image continuous_fst).isClosed

theorem hausdorff_quotient_of_closed_kernel {X Y : Type*} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [TopologicalSpace Y] {f : X → Y}
    (hf : IsQuotientMap f) (hk : IsClosed {p : X × X | f p.1=f p.2}) :
    T2Space Y := by
  have hclosed := closed_quotient_of_closed_kernel hf hk
  constructor
  intro x y hxy
  obtain ⟨a,ha⟩ := hf.surjective x
  obtain ⟨b,hb⟩ := hf.surjective y
  have hxclosed : IsClosed (f ⁻¹' {x}) := by
    have h := hk.preimage ((continuous_id : Continuous (id : X → X)).prodMk
      (continuous_const : Continuous (fun _ : X => a)))
    simpa [ha,Set.preimage,Set.setOf_app_iff] using h
  have hyclosed : IsClosed (f ⁻¹' {y}) := by
    have h := hk.preimage ((continuous_id : Continuous (id : X → X)).prodMk
      (continuous_const : Continuous (fun _ : X => b)))
    simpa [hb,Set.preimage,Set.setOf_app_iff] using h
  have hd : Disjoint (f ⁻¹' {x}) (f ⁻¹' {y}) := by
    refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    exact hxy ((Set.mem_singleton_iff.mp hz).symm.trans (Set.mem_singleton_iff.mp hz'))
  obtain ⟨U,V,hU,hV,hx,hy,huv⟩ := normal_separation hxclosed hyclosed hd
  refine ⟨(f '' Uᶜ)ᶜ,(f '' Vᶜ)ᶜ,(hclosed _ hU.isClosed_compl).isOpen_compl,
    (hclosed _ hV.isClosed_compl).isOpen_compl,?_,?_,?_⟩
  · rintro ⟨z,hz,hfz⟩
    exact hz (hx (Set.mem_singleton_iff.mpr hfz))
  · rintro ⟨z,hz,hfz⟩
    exact hz (hy (Set.mem_singleton_iff.mpr hfz))
  · refine Set.disjoint_left.mpr ?_
    intro z hz hz'
    obtain ⟨w,rfl⟩ := hf.surjective z
    have hw : w∈U := by by_contra hn; exact hz ⟨w,hn,rfl⟩
    have hw' : w∈V := by by_contra hn; exact hz' ⟨w,hn,rfl⟩
    exact Set.disjoint_left.mp huv hw hw'

theorem actualModel_hausdorff : T2Space Model := by
  apply hausdorff_quotient_of_closed_kernel (f := Quot.mk glue)
  · exact isQuotientMap_quot_mk
  · have he : {p : AllCharts × AllCharts | Quot.mk glue p.1=Quot.mk glue p.2}
      = {p : AllCharts × AllCharts | rel p.1 p.2} := by
      ext p; exact (rel_iff_model_eq p.1 p.2).symm
    rw [he]
    exact relClosed

#print axioms closed_quotient_of_closed_kernel
#print axioms hausdorff_quotient_of_closed_kernel
#print axioms actualModel_hausdorff
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def intoFinite (p : Chart false) : Model := Quot.mk glue (Sum.inl p)
def intoInfinity (p : Chart true) : Model := Quot.mk glue (Sum.inr p)
theorem cont_intoFinite : Continuous intoFinite :=
  (isQuotientMap_quot_mk (r:=glue)).continuous.comp continuous_inl
theorem cont_intoInfinity : Continuous intoInfinity :=
  (isQuotientMap_quot_mk (r:=glue)).continuous.comp continuous_inr

theorem two_closed_chart_cover :
    IsClosed (Set.range intoFinite) ∧ IsClosed (Set.range intoInfinity) ∧
    Set.range intoFinite ∪ Set.range intoInfinity = Set.univ := by
  refine ⟨(isCompact_range cont_intoFinite).isClosed,(isCompact_range cont_intoInfinity).isClosed,?_⟩
  ext x
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective x
  cases p with
  | inl p => exact iff_of_true (Or.inl ⟨p,rfl⟩) (Set.mem_univ _)
  | inr p => exact iff_of_true (Or.inr ⟨p,rfl⟩) (Set.mem_univ _)

theorem exact_finite_infinite_overlap (p : Chart false) (q : Chart true) :
    intoFinite p=intoInfinity q ↔
    ‖p.val.1‖=1 ∧ q.val.1=p.val.1⁻¹ ∧
      ∃ u : ℂ, ‖u‖=1 ∧ q.val.2=scale u (trans p.val.1 p.val.2) := by
  rw [intoFinite,intoInfinity,← rel_iff_model_eq]
  constructor
  · intro h
    obtain ⟨hb,u,hu,hf⟩ := h
    have hs : side (Sum.inl p) ≠ side (Sum.inr q) := by simp [side]
    obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs,base] using hb :
        ‖p.val.1‖=1 ∧ ‖q.val.1‖=1 ∧ q.val.1*p.val.1=1)
    have h0 : p.val.1≠0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
    have he : q.val.1=p.val.1⁻¹ := by rw [← one_div]; exact (eq_div_iff h0).2 hm
    exact ⟨hn,he,u,hu,by simpa [adj,hs,base,fiber,he,weight,trans] using hf⟩
  · rintro ⟨hn,he,u,hu,hf⟩
    exact glue_rel (Or.inr ⟨rfl,rfl,hn,he,u,hu,hf⟩)

theorem finite_interior_open :
    IsOpen {m : Model | ∃ p : Chart false, intoFinite p=m ∧ ‖p.val.1‖<1} := by
  have he : {m : Model | ∃ p : Chart false, intoFinite p=m ∧ ‖p.val.1‖<1} =
      (Set.range intoInfinity)ᶜ := by
    ext m
    constructor
    · rintro ⟨p,rfl,hp⟩ ⟨q,hq⟩
      exact (ne_of_lt hp) ((exact_finite_infinite_overlap p q).mp hq.symm).1
    · intro hm
      have h := Set.mem_univ m
      rw [← two_closed_chart_cover.2.2] at h
      rcases h with ⟨p,hp⟩|hq
      · refine ⟨p,hp,?_⟩
        have hle := p.property.1
        change ‖p.val.1‖≤1 at hle
        by_contra hn
        have he' : ‖p.val.1‖=1 := le_antisymm hle (le_of_not_gt hn)
        obtain ⟨q,_,_,hq⟩ := actual_gluing p he'
        exact hm ⟨q,hq.symm.trans hp⟩
      · exact False.elim (hm hq)
  rw [he]
  exact two_closed_chart_cover.2.1.isOpen_compl

#print axioms two_closed_chart_cover
#print axioms exact_finite_infinite_overlap
#print axioms finite_interior_open
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

-- The finite-base affine coordinate neighborhood includes the entire |t|=1 seam.
def finiteGood (p : AllCharts) : Prop := (side p=false ∨ base p≠0) ∧ (fiber p).2.2≠0
def affineT (p : AllCharts) : ℂ := if side p=false then base p else (base p)⁻¹
def affineX (p : AllCharts) : ℂ := (if side p=false then 1 else (base p)⁻¹^4) * (fiber p).1/(fiber p).2.2
def affineY (p : AllCharts) : ℂ := (if side p=false then 1 else (base p)⁻¹^6) * (fiber p).2.1/(fiber p).2.2
def affineCoords (p : AllCharts) : C4 := (affineT p,affineX p,affineY p,0)

theorem goodInvariant {p q : AllCharts} (hr : rel p q) : finiteGood p ↔ finiteGood q := by
  obtain ⟨hb,u,hu,hf⟩ := hr
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  by_cases hs : side p=side q
  · have ht : base p=base q := by simpa [baseRel,hs] using hb
    rw [adj,if_pos hs] at hf
    unfold finiteGood
    rw [← hs,← ht,hf]
    simp [scale,hu0]
  · obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs] using hb :
      ‖base p‖=1 ∧ ‖base q‖=1 ∧ base q*base p=1)
    have hp0 : base p≠0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
    have hq0 : base q≠0 := by intro h; rw [h,norm_zero] at hnq; norm_num at hnq
    rw [adj,if_neg hs] at hf
    simp [finiteGood,hp0,hq0,hf,scale,weight,hu0]

theorem goodOpen : IsOpen {p : AllCharts | finiteGood p} := by
  have h₁ : IsOpen {p : AllCharts | side p=false} :=
    (isOpen_discrete {false}).preimage cont_side
  have h₂ : IsOpen {p : AllCharts | base p≠0} :=
    (isClosed_eq cont_base continuous_const).isOpen_compl
  have h₃ : IsOpen {p : AllCharts | (fiber p).2.2≠0} :=
    (isClosed_eq (continuous_snd.comp (continuous_snd.comp cont_fiber)) continuous_const).isOpen_compl
  exact (h₁.union h₂).inter h₃

def finiteAffineDomain : Set Model := (Quot.mk glue) '' {p | finiteGood p}
theorem good_preimage : (Quot.mk glue) ⁻¹' finiteAffineDomain = {p | finiteGood p} := by
  ext p
  constructor
  · rintro ⟨q,hq,hqp⟩
    exact (goodInvariant ((rel_iff_model_eq q p).mpr hqp)).mp hq
  · intro hp
    exact ⟨p,hp,rfl⟩
theorem finiteAffineOpen : IsOpen finiteAffineDomain := by
  apply (isQuotientMap_quot_mk (r:=glue)).isOpen_preimage.mp
  rw [good_preimage]
  exact goodOpen

theorem coordInvariant {p q : AllCharts} (h : rel p q) (hp : finiteGood p) :
    affineCoords p=affineCoords q := by
  obtain ⟨hb,u,hu,hf⟩ := h
  have hu0 : u≠0 := by intro he; rw [he,norm_zero] at hu; norm_num at hu
  have hw0 := hp.2
  by_cases hs : side p=side q
  · have ht : base p=base q := by simpa [baseRel,hs] using hb
    rw [adj,if_pos hs] at hf
    simp only [affineCoords,affineT,affineX,affineY,← hs,← ht,hf,scale]
    by_cases hsp : side p=false <;> simp only [hsp,if_true,if_false] <;> congr 2 <;> field_simp [hu0,hw0] <;> ring
    all_goals rw [mul_assoc _ u u⁻¹,mul_inv_cancel₀ hu0,mul_one]
  · obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs] using hb :
      ‖base p‖=1 ∧ ‖base q‖=1 ∧ base q*base p=1)
    have hp0 : base p≠0 := by intro he; rw [he,norm_zero] at hn; norm_num at hn
    have hq0 : base q≠0 := by intro he; rw [he,norm_zero] at hnq; norm_num at hnq
    have he : base q=(base p)⁻¹ := by rw [← one_div]; exact (eq_div_iff hp0).2 hm
    rw [adj,if_neg hs] at hf
    by_cases hsp : side p=false
    · have hsq : side q=true := by cases hq : side q <;> simp_all
      simp only [affineCoords,affineT,affineX,affineY,hsp,hsq,if_true,Bool.true_eq_false,if_false,
        he,inv_inv,hf,scale,weight]
      congr 2 <;> field_simp <;> ring
    · have hsq : side q=false := by cases hq : side q <;> cases hp' : side p <;> simp_all
      simp only [affineCoords,affineT,affineX,affineY,hsp,hsq,if_true,if_false,he,hf,scale,weight]
      congr 2 <;> field_simp <;> ring

theorem actualAffineEquation (p : AllCharts) (hp : finiteGood p) :
    (affineY p)^2=(affineX p)^3+((affineT p)^12-1) := by
  cases p with
  | inl p =>
    have hw : p.val.2.2.2≠0 := hp.2
    have he := p.property.2.2
    change eqn (b false p.val.1) p.val.2=0 at he
    simp [affineY,affineX,affineT,side,base,fiber,b,eqn] at he ⊢
    field_simp
    linear_combination p.val.2.2.2^2 * he
  | inr p =>
    have hw : p.val.2.2.2≠0 := hp.2
    have ht : p.val.1≠0 := by simpa [finiteGood,side,base] using hp.1
    have he := p.property.2.2
    change eqn (b true p.val.1) p.val.2=0 at he
    simp [affineY,affineX,affineT,side,base,fiber,b,eqn] at he ⊢
    field_simp
    linear_combination (p.val.1^24*p.val.2.2.2^2) * he

#print axioms goodInvariant
#print axioms finiteAffineOpen
#print axioms coordInvariant
#print axioms actualAffineEquation
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

abbrev GoodSet := {p : AllCharts | finiteGood p}

theorem cont_affineCoords : ContinuousOn affineCoords GoodSet := by
  have hsO : IsOpen {p : AllCharts | side p=false} :=
    (isOpen_discrete {false}).preimage cont_side
  have hsC : IsClosed {p : AllCharts | side p=false} :=
    (isClosed_discrete {false}).preimage cont_side
  have hnC : IsClosed {p : AllCharts | ¬side p=false} := hsO.isClosed_compl
  have hw : Continuous (fun p : AllCharts => (fiber p).2.2) :=
    continuous_snd.comp (continuous_snd.comp cont_fiber)
  have hx : Continuous (fun p : AllCharts => (fiber p).1) := continuous_fst.comp cont_fiber
  have hy : Continuous (fun p : AllCharts => (fiber p).2.1) := continuous_fst.comp (continuous_snd.comp cont_fiber)
  have hT : ContinuousOn affineT GoodSet := by
    unfold affineT
    apply ContinuousOn.if
    · simp [frontier,hsC.closure_eq,hsO.interior_eq]
    · exact cont_base.continuousOn
    · rw [hnC.closure_eq]
      exact cont_base.continuousOn.inv₀ (fun p hp => hp.1.1.resolve_left hp.2)
  have hK (n : ℕ) : ContinuousOn (fun p => if side p=false then (1:ℂ) else (base p)⁻¹^n) GoodSet := by
    apply ContinuousOn.if
    · simp [frontier,hsC.closure_eq,hsO.interior_eq]
    · exact continuous_const.continuousOn
    · rw [hnC.closure_eq]
      exact (cont_base.continuousOn.inv₀ (fun p hp => hp.1.1.resolve_left hp.2)).pow n
  have hX : ContinuousOn affineX GoodSet := ((hK 4).mul hx.continuousOn).div hw.continuousOn (fun p hp => hp.2)
  have hY : ContinuousOn affineY GoodSet := ((hK 6).mul hy.continuousOn).div hw.continuousOn (fun p hp => hp.2)
  exact hT.prodMk (hX.prodMk (hY.prodMk continuous_const.continuousOn))

abbrev PreimageGood := (Quot.mk glue) ⁻¹' finiteAffineDomain
def restrictQuot : PreimageGood → finiteAffineDomain := finiteAffineDomain.restrictPreimage (Quot.mk glue)
theorem restrictQuot_map : IsQuotientMap restrictQuot :=
  (isQuotientMap_quot_mk (r:=glue)).restrictPreimage_isOpen finiteAffineOpen
def chooseGood (m : finiteAffineDomain) : PreimageGood :=
  Classical.choose (restrictQuot_map.surjective m)
theorem chooseGood_spec (m : finiteAffineDomain) : restrictQuot (chooseGood m)=m :=
  Classical.choose_spec (restrictQuot_map.surjective m)
theorem preimage_good (p : PreimageGood) : finiteGood p.val := by
  have h := p.property
  change p.val ∈ (Quot.mk glue) ⁻¹' finiteAffineDomain at h
  rw [good_preimage] at h
  exact h
def descendedCoords (m : finiteAffineDomain) := affineCoords (chooseGood m).val
theorem descended_compute (p : PreimageGood) : descendedCoords (restrictQuot p)=affineCoords p.val := by
  apply coordInvariant
  · apply (rel_iff_model_eq _ _).2
    exact congrArg Subtype.val (chooseGood_spec (restrictQuot p))
  · exact preimage_good _
theorem descendedContinuous : Continuous descendedCoords := by
  apply restrictQuot_map.continuous_iff.mpr
  have h : descendedCoords ∘ restrictQuot = PreimageGood.restrict affineCoords := by
    funext p
    exact descended_compute p
  rw [h,← continuousOn_iff_continuous_restrict]
  change ContinuousOn affineCoords ((Quot.mk glue) ⁻¹' finiteAffineDomain)
  rw [good_preimage]
  exact cont_affineCoords
theorem descendedEquation (p : finiteAffineDomain) :
    (descendedCoords p).2.2.1^2=(descendedCoords p).2.1^3+((descendedCoords p).1^12-1) :=
  actualAffineEquation _ (preimage_good (chooseGood p))

#print axioms cont_affineCoords
#print axioms descended_compute
#print axioms descendedContinuous
#print axioms descendedEquation
end ThomasYauCompact

namespace ThomasYauCompact
theorem affineRepresentative (t x y : ℂ) (h : y^2=x^3+(t^12-1)) :
    ∃ p : AllCharts, finiteGood p ∧ affineCoords p=(t,x,y,0) := by
  by_cases ht : ‖t‖≤1
  · let v : Fiber := (x,y,1)
    have hv : v≠0 := by intro he; have hh := congrArg (fun z : Fiber => z.2.2) he; simp [v] at hh
    obtain ⟨u,hu,hn⟩ := normalizes v hv
    have he : eqn (b false t) v=0 := by simp [eqn,b,v]; linear_combination h
    let p : Chart false := ⟨(t,scale u v),by
      change ‖t‖≤1 ∧ ‖scale u v‖=1 ∧ eqn (b false t) (scale u v)=0
      exact ⟨ht,hn,by rw [homogeneous,he,mul_zero]⟩⟩
    refine ⟨Sum.inl p, ⟨Or.inl rfl,by simp [fiber,p,scale,v,hu]⟩,?_⟩
    simp [affineCoords,affineT,affineX,affineY,side,base,fiber,p,scale,v,hu]
  · have htn : t≠0 := by intro he; simp [he] at ht
    have hti : ‖t⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge ht))
    let v : Fiber := trans t (x,y,1)
    have hv : v≠0 := by intro he; have hh := congrArg (fun z : Fiber => z.2.2) he; simp [v,trans] at hh
    obtain ⟨u,hu,hn⟩ := normalizes v hv
    have he : eqn (b true t⁻¹) v=0 := by
      change eqn (b true t⁻¹) (trans t (x,y,1))=0
      rw [trans_eqn _ htn]
      have hzero : eqn (b false t) (x,y,1)=0 := by simp [eqn,b]; linear_combination h
      rw [hzero,mul_zero]
    let p : Chart true := ⟨(t⁻¹,scale u v),by
      change ‖t⁻¹‖≤1 ∧ ‖scale u v‖=1 ∧ eqn (b true t⁻¹) (scale u v)=0
      exact ⟨hti,hn,by rw [homogeneous,he,mul_zero]⟩⟩
    refine ⟨Sum.inr p,⟨Or.inr (by simp [base,p,htn]),by simp [fiber,p,scale,v,trans,hu]⟩,?_⟩
    simp [affineCoords,affineT,affineX,affineY,side,base,fiber,p,scale,v,trans,hu]
    constructor <;> field_simp

theorem descended_surj (t x y : ℂ) (h : y^2=x^3+(t^12-1)) :
    ∃ m : finiteAffineDomain, descendedCoords m=(t,x,y,0) := by
  obtain ⟨p,hp,he⟩ := affineRepresentative t x y h
  have hg : p ∈ PreimageGood := by
    change p ∈ (Quot.mk glue) ⁻¹' finiteAffineDomain
    rw [good_preimage]
    exact hp
  exact ⟨restrictQuot ⟨p,hg⟩,(descended_compute ⟨p,hg⟩).trans he⟩
#print axioms affineRepresentative
#print axioms descended_surj
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

theorem fiber_norm (p : AllCharts) : ‖fiber p‖=1 := by cases p with | inl p => exact p.property.2.1 | inr p => exact p.property.2.1
theorem base_norm (p : AllCharts) : ‖base p‖≤1 := by cases p with | inl p => exact p.property.1 | inr p => exact p.property.1

theorem phase_from_ratios (p q : Fiber) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hw : p.2.2≠0) (hw' : q.2.2≠0)
    (hx : p.1/p.2.2=q.1/q.2.2) (hy : p.2.1/p.2.2=q.2.1/q.2.2) :
    ∃ u : ℂ, ‖u‖=1 ∧ q=scale u p := by
  let u := q.2.2/p.2.2
  have he : q=scale u p := by
    apply Prod.ext
    · change q.1 = (q.2.2/p.2.2)*p.1
      field_simp at hx ⊢
      linear_combination -hx
    · apply Prod.ext
      · change q.2.1 = (q.2.2/p.2.2)*p.2.1
        field_simp at hy ⊢
        linear_combination -hy
      · change q.2.2 = (q.2.2/p.2.2)*p.2.2
        field_simp
  refine ⟨u,?_,he⟩
  have hn := hq
  rw [he,scale_norm,hp,mul_one] at hn
  exact hn

theorem eq_coords_rel {p q : AllCharts} (hp : finiteGood p) (hq : finiteGood q)
    (he : affineCoords p=affineCoords q) : rel p q := by
  have ht : affineT p=affineT q := congrArg Prod.fst he
  have hx : affineX p=affineX q := congrArg (fun a : C4 => a.2.1) he
  have hy : affineY p=affineY q := congrArg (fun a : C4 => a.2.2.1) he
  have hw := hp.2
  have hw' := hq.2
  by_cases hs : side p=side q
  · have hb : base p=base q := by
      by_cases hsp : side p=false
      · have hsq : side q=false := hs.symm.trans hsp
        simpa [affineT,hsp,hsq] using ht
      · have hsq : side q≠false := fun hh => hsp (hs.trans hh)
        simpa [affineT,hsp,hsq] using ht
    have ex : (fiber p).1/(fiber p).2.2=(fiber q).1/(fiber q).2.2 := by
      by_cases hsp : side p=false
      · have hsq : side q=false := hs.symm.trans hsp
        simpa [affineX,hsp,hsq] using hx
      · have hsq : side q≠false := fun hh => hsp (hs.trans hh)
        have h0 := hp.1.resolve_left hsp
        simp [affineX,hsp,hsq,← hb] at hx
        field_simp [h0,hw,hw'] at hx ⊢
        apply mul_left_cancel₀ (pow_ne_zero 4 h0)
        linear_combination hx
    have ey : (fiber p).2.1/(fiber p).2.2=(fiber q).2.1/(fiber q).2.2 := by
      by_cases hsp : side p=false
      · have hsq : side q=false := hs.symm.trans hsp
        simpa [affineY,hsp,hsq] using hy
      · have hsq : side q≠false := fun hh => hsp (hs.trans hh)
        have h0 := hp.1.resolve_left hsp
        simp [affineY,hsp,hsq,← hb] at hy
        field_simp [h0,hw,hw'] at hy ⊢
        apply mul_left_cancel₀ (pow_ne_zero 6 h0)
        linear_combination hy
    obtain ⟨u,hu,heq⟩ := phase_from_ratios _ _ (fiber_norm p) (fiber_norm q) hw hw' ex ey
    exact ⟨by simp [baseRel,hs,hb],u,hu,by simpa [adj,hs] using heq⟩
  · have hprod : base q * base p=1 := by
      by_cases hsp : side p=false
      · have hsq : side q≠false := fun hh => hs (hsp.trans hh.symm)
        have h0 := hq.1.resolve_left hsq
        have h : base p=(base q)⁻¹ := by simpa [affineT,hsp,hsq] using ht
        rw [h,mul_inv_cancel₀ h0]
      · have hsq : side q=false := by cases a : side p <;> cases b : side q <;> simp_all
        have h0 := hp.1.resolve_left hsp
        have h : (base p)⁻¹=base q := by simpa [affineT,hsp,hsq] using ht
        rw [← h,inv_mul_cancel₀ h0]
    have hnprod : ‖base q‖*‖base p‖=1 := by rw [← norm_mul,hprod,norm_one]
    have hn : ‖base p‖=1 := by
      have hle := base_norm p
      have hle' := base_norm q
      nlinarith [norm_nonneg (base p),norm_nonneg (base q),
        mul_nonneg (sub_nonneg.mpr hle') (norm_nonneg (base p))]
    have hn' : ‖base q‖=1 := by simpa [hn] using hnprod
    have hp0 : base p≠0 := by intro hh; rw [hh,norm_zero] at hn; norm_num at hn
    have hq0 : base q≠0 := by intro hh; rw [hh,norm_zero] at hn'; norm_num at hn'
    have hweight : ‖weight (base q) (fiber p)‖=1 := by
      simp [weight,Prod.norm_def,norm_mul,norm_pow,hn',← Prod.norm_def,fiber_norm]
    have ex : (weight (base q) (fiber p)).1/(weight (base q) (fiber p)).2.2=(fiber q).1/(fiber q).2.2 := by
      by_cases hsp : side p=false
      · have hsq : side q≠false := fun hh => hs (hsp.trans hh.symm)
        simp [affineX,hsp,hsq] at hx
        simp [weight]
        field_simp [hq0,hw,hw'] at hx ⊢
        linear_combination hx
      · have hsq : side q=false := by cases a : side p <;> cases b : side q <;> simp_all
        have hb : (base p)⁻¹=base q := by simpa [affineT,hsp,hsq] using ht
        simpa [affineX,hsp,hsq,hb,weight] using hx
    have ey : (weight (base q) (fiber p)).2.1/(weight (base q) (fiber p)).2.2=(fiber q).2.1/(fiber q).2.2 := by
      by_cases hsp : side p=false
      · have hsq : side q≠false := fun hh => hs (hsp.trans hh.symm)
        simp [affineY,hsp,hsq] at hy
        simp [weight]
        field_simp [hq0,hw,hw'] at hy ⊢
        linear_combination hy
      · have hsq : side q=false := by cases a : side p <;> cases b : side q <;> simp_all
        have hb : (base p)⁻¹=base q := by simpa [affineT,hsp,hsq] using ht
        simpa [affineY,hsp,hsq,hb,weight] using hy
    obtain ⟨u,hu,heq⟩ := phase_from_ratios _ _ hweight (fiber_norm q) hw hw' ex ey
    exact ⟨by simp [baseRel,hs,hn,hn',hprod],u,hu,by simpa [adj,hs] using heq⟩

theorem descended_injective : Function.Injective descendedCoords := by
  intro p q h
  have hr := eq_coords_rel (preimage_good (chooseGood p)) (preimage_good (chooseGood q)) h
  apply Subtype.ext
  have he := (rel_iff_model_eq _ _).mp hr
  exact (congrArg Subtype.val (chooseGood_spec p)).symm.trans
    (he.trans (congrArg Subtype.val (chooseGood_spec q)))

#print axioms eq_coords_rel
#print axioms descended_injective
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def AffineSet : Set C4 := {z | z.2.2.1^2=z.2.1^3+(z.1^12-1) ∧ z.2.2.2=0}
abbrev Affine := AffineSet
def coordMap (m : finiteAffineDomain) : Affine :=
  ⟨descendedCoords m, descendedEquation m, rfl⟩
theorem coordMap_bij : Function.Bijective coordMap := by
  refine ⟨fun p q h => descended_injective (congrArg Subtype.val h),?_⟩
  intro z
  obtain ⟨m,hm⟩ := descended_surj z.val.1 z.val.2.1 z.val.2.2.1 z.property.1
  refine ⟨m,Subtype.ext ?_⟩
  change descendedCoords m=z.val
  rw [hm,← z.property.2]
theorem cont_coordMap : Continuous coordMap :=
  descendedContinuous.subtype_mk _
def coordEquiv : finiteAffineDomain ≃ Affine := Equiv.ofBijective coordMap coordMap_bij

-- An explicit normalized representative, not a chosen abstract inverse.
def unitNorm (p : Fiber) := scale (‖p‖:ℂ)⁻¹ p
theorem unitNorm_norm (p : Fiber) (hp : p≠0) : ‖unitNorm p‖=1 := by
  rw [unitNorm,scale_norm,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hp)
theorem unitNorm_cont : ContinuousOn unitNorm {p : Fiber | p≠0} := by
  have h : ContinuousOn (fun p : Fiber => ((‖p‖:ℂ)⁻¹)) {p : Fiber | p≠0} :=
    (Complex.continuous_ofReal.comp continuous_norm).continuousOn.inv₀
      (fun p hp => by change (‖p‖:ℂ)≠0; exact_mod_cast norm_ne_zero_iff.mpr hp)
  unfold unitNorm scale
  exact (h.mul continuous_fst.continuousOn).prodMk
    ((h.mul (continuous_fst.comp continuous_snd).continuousOn).prodMk
     (h.mul (continuous_snd.comp continuous_snd).continuousOn))

def affineFiber (z : Affine) : Fiber := (z.val.2.1,z.val.2.2.1,1)
theorem affineFiber_cont : Continuous affineFiber := by unfold affineFiber; fun_prop
theorem affineFiber_nz (z : Affine) : affineFiber z≠0 := by
  intro he; have hh := congrArg (fun p : Fiber => p.2.2) he; simp [affineFiber] at hh

def finitePart : Set Affine := {z | ‖z.val.1‖≤1}
def infPart : Set Affine := {z | 1≤‖z.val.1‖}
def finiteLift (z : finitePart) : Chart false :=
  ⟨(z.val.val.1,unitNorm (affineFiber z.val)),by
    change ‖z.val.val.1‖≤1 ∧ ‖unitNorm (affineFiber z.val)‖=1 ∧ _
    refine ⟨z.property,unitNorm_norm _ (affineFiber_nz _),?_⟩
    unfold unitNorm
    rw [homogeneous]
    have he : eqn (b false z.val.val.1) (affineFiber z.val)=0 := by
      simp [eqn,b,affineFiber]
      linear_combination z.val.property.1
    rw [he,mul_zero]⟩
theorem cont_finiteLift : Continuous finiteLift := by
  apply Continuous.subtype_mk
  have h : Continuous (fun z : finitePart => affineFiber z.val) := affineFiber_cont.comp continuous_subtype_val
  have hn : Continuous (fun z : finitePart => unitNorm (affineFiber z.val)) :=
    unitNorm_cont.comp_continuous h (fun z => affineFiber_nz z.val)
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk hn

def outerFiber (z : Affine) := trans z.val.1 (affineFiber z)
theorem outerFiber_cont : ContinuousOn outerFiber infPart := by
  have ht : Continuous (fun z : Affine => z.val.1) := continuous_fst.comp continuous_subtype_val
  have hc : ContinuousOn (fun z : Affine => z.val.1⁻¹) infPart :=
    ht.continuousOn.inv₀ (fun z hz h => by change 1≤‖z.val.1‖ at hz; rw [h,norm_zero] at hz; norm_num at hz)
  unfold outerFiber trans
  exact ((hc.pow 4).mul (continuous_fst.comp affineFiber_cont).continuousOn).prodMk
    (((hc.pow 6).mul (continuous_fst.comp (continuous_snd.comp affineFiber_cont)).continuousOn).prodMk
      (continuous_snd.comp (continuous_snd.comp affineFiber_cont)).continuousOn)
theorem outerFiber_nz (z : Affine) : outerFiber z≠0 := by
  intro he; have hh := congrArg (fun p : Fiber => p.2.2) he; simp [outerFiber,trans,affineFiber] at hh

def infLift (z : infPart) : Chart true :=
  ⟨(z.val.val.1⁻¹,unitNorm (outerFiber z.val)),by
    have ht : 1≤‖z.val.val.1‖ := z.property
    have h0 : z.val.val.1≠0 := by intro h; rw [h,norm_zero] at ht; norm_num at ht
    change ‖z.val.val.1⁻¹‖≤1 ∧ ‖unitNorm (outerFiber z.val)‖=1 ∧ _
    refine ⟨by rw [norm_inv]; exact inv_le_one_of_one_le₀ ht,unitNorm_norm _ (outerFiber_nz _),?_⟩
    unfold unitNorm outerFiber
    rw [homogeneous,trans_eqn _ h0]
    have he : eqn (b false z.val.val.1) (affineFiber z.val)=0 := by
      simp [eqn,b,affineFiber]; linear_combination z.val.property.1
    rw [he,mul_zero,mul_zero]⟩
theorem cont_infLift : Continuous infLift := by
  apply Continuous.subtype_mk
  have h0 (z : infPart) : z.val.val.1≠0 := by
    have ht : 1≤‖z.val.val.1‖ := z.property
    intro h; rw [h,norm_zero] at ht; norm_num at ht
  have h : Continuous (fun z : infPart => outerFiber z.val) :=
    continuousOn_iff_continuous_restrict.mp outerFiber_cont
  have hn : Continuous (fun z : infPart => unitNorm (outerFiber z.val)) :=
    unitNorm_cont.comp_continuous h (fun z => outerFiber_nz z.val)
  exact (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀ h0)).prodMk hn

#print axioms coordMap_bij
#print axioms cont_finiteLift
#print axioms cont_infLift
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

theorem normScale_nz (v : Fiber) (hv : v≠0) : (‖v‖:ℂ)⁻¹≠0 :=
  inv_ne_zero (by exact_mod_cast norm_ne_zero_iff.mpr hv)

def finitePre (z : finitePart) : PreimageGood := ⟨Sum.inl (finiteLift z),by
  change Sum.inl (finiteLift z) ∈ (Quot.mk glue) ⁻¹' finiteAffineDomain
  rw [good_preimage]
  change finiteGood _
  refine ⟨Or.inl rfl,?_⟩
  have hu := normScale_nz _ (affineFiber_nz z.val)
  simpa [fiber,finiteLift,unitNorm,scale,affineFiber] using hu⟩

def infPre (z : infPart) : PreimageGood := ⟨Sum.inr (infLift z),by
  change Sum.inr (infLift z) ∈ (Quot.mk glue) ⁻¹' finiteAffineDomain
  rw [good_preimage]
  change finiteGood _
  have hz : z.val.val.1≠0 := by
    have ht : 1≤‖z.val.val.1‖ := z.property
    intro h; rw [h,norm_zero] at ht; norm_num at ht
  have hu := normScale_nz _ (outerFiber_nz z.val)
  exact ⟨Or.inr (by simp [base,infLift,hz]),by simpa [fiber,infLift,unitNorm,scale,outerFiber,trans,affineFiber] using hu⟩⟩

theorem finite_compute (z : finitePart) : affineCoords (finitePre z).val=z.val.val := by
  have hu := normScale_nz _ (affineFiber_nz z.val)
  have hz := z.val.property.2
  let u : ℂ := (‖affineFiber z.val‖:ℂ)⁻¹
  change (z.val.val.1, (if false=false then 1 else z.val.val.1⁻¹^4)*(u*z.val.val.2.1)/(u*1),
    (if false=false then 1 else z.val.val.1⁻¹^6)*(u*z.val.val.2.2.1)/(u*1),0)=z.val.val
  simp only [if_true,one_mul,mul_one,mul_div_cancel_left₀ _ hu]
  change u≠0 at hu
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change u*z.val.val.2.1/u=z.val.val.2.1
      field_simp
    · apply Prod.ext
      · change u*z.val.val.2.2.1/u=z.val.val.2.2.1
        field_simp
      · exact hz.symm

theorem inf_compute (z : infPart) : affineCoords (infPre z).val=z.val.val := by
  have hu := normScale_nz _ (outerFiber_nz z.val)
  have hz := z.val.property.2
  have ht : z.val.val.1≠0 := by
    have he : 1≤‖z.val.val.1‖ := z.property
    intro h; rw [h,norm_zero] at he; norm_num at he
  let u : ℂ := (‖outerFiber z.val‖:ℂ)⁻¹
  change (z.val.val.1⁻¹⁻¹,
    (if true=false then 1 else z.val.val.1⁻¹⁻¹^4)*(u*(z.val.val.1⁻¹^4*z.val.val.2.1))/(u*1),
    (if true=false then 1 else z.val.val.1⁻¹⁻¹^6)*(u*(z.val.val.1⁻¹^6*z.val.val.2.2.1))/(u*1),0)=z.val.val
  simp only [inv_inv,Bool.true_eq_false,if_false,mul_one]
  change u≠0 at hu
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change z.val.val.1^4*(u*(z.val.val.1⁻¹^4*z.val.val.2.1))/u=z.val.val.2.1
      field_simp [ht,hu]
    · apply Prod.ext
      · change z.val.val.1^6*(u*(z.val.val.1⁻¹^6*z.val.val.2.2.1))/u=z.val.val.2.2.1
        field_simp [ht,hu]
      · exact hz.symm

theorem finite_inverse (z : finitePart) : coordEquiv.symm z.val=restrictQuot (finitePre z) := by
  apply coordEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact ((descended_compute (finitePre z)).trans (finite_compute z)).symm

theorem inf_inverse (z : infPart) : coordEquiv.symm z.val=restrictQuot (infPre z) := by
  apply coordEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact ((descended_compute (infPre z)).trans (inf_compute z)).symm

theorem cont_finitePre : Continuous finitePre :=
  (continuous_inl.comp cont_finiteLift).subtype_mk _
theorem cont_infPre : Continuous infPre :=
  (continuous_inr.comp cont_infLift).subtype_mk _

theorem cont_coordInverse : Continuous coordEquiv.symm := by
  have hfinite : ContinuousOn coordEquiv.symm finitePart := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he : finitePart.restrict coordEquiv.symm=restrictQuot ∘ finitePre := by
      funext z; exact finite_inverse z
    rw [he]
    exact restrictQuot_map.continuous.comp cont_finitePre
  have hinf : ContinuousOn coordEquiv.symm infPart := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he : infPart.restrict coordEquiv.symm=restrictQuot ∘ infPre := by
      funext z; exact inf_inverse z
    rw [he]
    exact restrictQuot_map.continuous.comp cont_infPre
  have hc : Continuous (fun z : Affine => ‖z.val.1‖) := (continuous_fst.comp continuous_subtype_val).norm
  have hf : IsClosed finitePart := isClosed_le hc continuous_const
  have hi : IsClosed infPart := isClosed_le continuous_const hc
  have hu : finitePart ∪ infPart = Set.univ := by
    ext z
    exact iff_of_true (le_total ‖z.val.1‖ 1) trivial
  have h := hfinite.union_isClosed hf hi hinf
  rw [hu] at h
  exact continuous_iff_continuousOn_univ.mpr h

def actualAffineHomeo : finiteAffineDomain ≃ₜ Affine where
  toEquiv := coordEquiv
  continuous_toFun := cont_coordMap
  continuous_invFun := cont_coordInverse

#print axioms finite_inverse
#print axioms inf_inverse
#print axioms cont_coordInverse
#print axioms actualAffineHomeo
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def finiteYGood (p : AllCharts) : Prop := (side p=false ∨ base p≠0) ∧ (fiber p).2.1≠0
def finiteYDomain : Set Model := (Quot.mk glue) '' {p | finiteYGood p}
def yChartZ (p : AllCharts) : ℂ := (if side p=false then 1 else base p^2)*(fiber p).1/(fiber p).2.1
def yChartW (p : AllCharts) : ℂ := (if side p=false then 1 else base p^6)*(fiber p).2.2/(fiber p).2.1
def yChartCoords (p : AllCharts) : C4 := (affineT p,yChartZ p,yChartW p,0)

theorem yGoodInvariant {p q : AllCharts} (hr : rel p q) : finiteYGood p ↔ finiteYGood q := by
  obtain ⟨hb,u,hu,hf⟩ := hr
  have hu0 : u≠0 := by intro h; rw [h,norm_zero] at hu; norm_num at hu
  by_cases hs : side p=side q
  · have ht : base p=base q := by simpa [baseRel,hs] using hb
    rw [adj,if_pos hs] at hf
    unfold finiteYGood
    rw [← hs,← ht,hf]
    simp [scale,hu0]
  · obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs] using hb :
      ‖base p‖=1 ∧ ‖base q‖=1 ∧ base q*base p=1)
    have hp0 : base p≠0 := by intro h; rw [h,norm_zero] at hn; norm_num at hn
    have hq0 : base q≠0 := by intro h; rw [h,norm_zero] at hnq; norm_num at hnq
    rw [adj,if_neg hs] at hf
    simp [finiteYGood,hp0,hq0,hf,scale,weight,hu0]

theorem finiteYOpen : IsOpen finiteYDomain := by
  apply (isQuotientMap_quot_mk (r:=glue)).isOpen_preimage.mp
  have he : (Quot.mk glue) ⁻¹' finiteYDomain = {p | finiteYGood p} := by
    ext p
    constructor
    · rintro ⟨q,hq,hqp⟩
      exact (yGoodInvariant ((rel_iff_model_eq q p).mpr hqp)).mp hq
    · intro hp; exact ⟨p,hp,rfl⟩
  rw [he]
  have h₁ : IsOpen {p : AllCharts | side p=false} := (isOpen_discrete {false}).preimage cont_side
  have h₂ : IsOpen {p : AllCharts | base p≠0} := (isClosed_eq cont_base continuous_const).isOpen_compl
  have h₃ : IsOpen {p : AllCharts | (fiber p).2.1≠0} :=
    (isClosed_eq (continuous_fst.comp (continuous_snd.comp cont_fiber)) continuous_const).isOpen_compl
  exact (h₁.union h₂).inter h₃

theorem yCoordInvariant {p q : AllCharts} (h : rel p q) (hp : finiteYGood p) :
    yChartCoords p=yChartCoords q := by
  obtain ⟨hb,u,hu,hf⟩ := h
  have hu0 : u≠0 := by intro he; rw [he,norm_zero] at hu; norm_num at hu
  have hw0 := hp.2
  by_cases hs : side p=side q
  · have ht : base p=base q := by simpa [baseRel,hs] using hb
    rw [adj,if_pos hs] at hf
    simp only [yChartCoords,affineT,yChartZ,yChartW,← hs,← ht,hf,scale]
    by_cases hsp : side p=false <;> simp only [hsp,if_true,if_false] <;> congr 2 <;> field_simp <;> ring
  · obtain ⟨hn,hnq,hm⟩ := (by simpa [baseRel,hs] using hb :
      ‖base p‖=1 ∧ ‖base q‖=1 ∧ base q*base p=1)
    have hp0 : base p≠0 := by intro he; rw [he,norm_zero] at hn; norm_num at hn
    have hq0 : base q≠0 := by intro he; rw [he,norm_zero] at hnq; norm_num at hnq
    have he : base q=(base p)⁻¹ := by rw [← one_div]; exact (eq_div_iff hp0).2 hm
    rw [adj,if_neg hs] at hf
    by_cases hsp : side p=false
    · have hsq : side q=true := by cases hq : side q <;> simp_all
      simp only [yChartCoords,affineT,yChartZ,yChartW,hsp,hsq,if_true,Bool.true_eq_false,if_false,
        he,inv_inv,hf,scale,weight]
      congr 2 <;> field_simp <;> ring
    · have hsq : side q=false := by cases hq : side q <;> cases hp' : side p <;> simp_all
      simp only [yChartCoords,affineT,yChartZ,yChartW,hsp,hsq,if_true,if_false,he,hf,scale,weight]
      congr 2 <;> field_simp <;> ring

theorem actualYEquation (p : AllCharts) (hp : finiteYGood p) :
    yChartW p=(yChartZ p)^3+((affineT p)^12-1)*(yChartW p)^3 := by
  cases p with
  | inl p =>
    have hw : p.val.2.2.1≠0 := hp.2
    have he := p.property.2.2
    change eqn (b false p.val.1) p.val.2=0 at he
    simp [yChartW,yChartZ,affineT,side,base,fiber,b,eqn] at he ⊢
    field_simp
    linear_combination p.val.2.2.1 * he
  | inr p =>
    have hw : p.val.2.2.1≠0 := hp.2
    have ht : p.val.1≠0 := by simpa [finiteYGood,side,base] using hp.1
    have he := p.property.2.2
    change eqn (b true p.val.1) p.val.2=0 at he
    simp [yChartW,yChartZ,affineT,side,base,fiber,b,eqn] at he ⊢
    field_simp
    linear_combination (p.val.1^18 * p.val.2.2.1^4) * he

theorem allFiber_W_or_Y (p : AllCharts) : (fiber p).2.2≠0 ∨ (fiber p).2.1≠0 := by
  have hp : eqn (b (side p) (base p)) (fiber p)=0 := by
    cases p with | inl p => exact p.property.2.2 | inr p => exact p.property.2.2
  have hn := fiber_norm p
  by_contra! h
  have hx : (fiber p).1=0 := by
    have he : (fiber p).1^3=0 := by simpa [eqn,h.1,h.2] using hp
    exact pow_eq_zero he
  simp [Prod.norm_def,hx,h.1,h.2] at hn

theorem section_at_W_zero (p : AllCharts) (h : (fiber p).2.2=0) :
    (fiber p).1=0 ∧ (fiber p).2.1≠0 := by
  have hp : eqn (b (side p) (base p)) (fiber p)=0 := by
    cases p with | inl p => exact p.property.2.2 | inr p => exact p.property.2.2
  have hx : (fiber p).1=0 := by
    have he : (fiber p).1^3=0 := by simpa [eqn,h] using hp
    exact pow_eq_zero he
  exact ⟨hx,(allFiber_W_or_Y p).resolve_left (not_not_intro h)⟩

#print axioms finiteYOpen
#print axioms yCoordInvariant
#print axioms actualYEquation
#print axioms section_at_W_zero
end ThomasYauCompact

namespace ThomasYauCompact
theorem actual_chart_transition (p : AllCharts) (hw : finiteGood p) (hy : finiteYGood p) :
    yChartZ p = affineX p/affineY p ∧ yChartW p = (affineY p)⁻¹ := by
  have hW := hw.2
  have hY := hy.2
  by_cases hs : side p=false
  · simp only [yChartZ,yChartW,affineX,affineY,hs,if_true,one_mul]
    constructor <;> field_simp
  · have ht := hw.1.resolve_left hs
    simp only [yChartZ,yChartW,affineX,affineY,hs,if_false]
    constructor <;> field_simp [ht,hW,hY] <;> ring

theorem ySectionCoords (p : AllCharts) (hy : finiteYGood p) (h : (fiber p).2.2=0) :
    yChartCoords p = (affineT p,0,0,0) := by
  have hx := (section_at_W_zero p h).1
  simp [yChartCoords,yChartZ,yChartW,hx,h]

theorem finiteBase_covered (p : AllCharts) (h : side p=false ∨ base p≠0) :
    (Quot.mk glue p : Model) ∈ finiteAffineDomain ∪ finiteYDomain := by
  rcases allFiber_W_or_Y p with hw|hy
  · exact Or.inl ⟨p,⟨h,hw⟩,rfl⟩
  · exact Or.inr ⟨p,⟨h,hy⟩,rfl⟩

#print axioms actual_chart_transition
#print axioms ySectionCoords
#print axioms finiteBase_covered
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff
abbrev YGoodSet := {p : AllCharts | finiteYGood p}

theorem cont_yCoords : ContinuousOn yChartCoords YGoodSet := by
  have hsO : IsOpen {p : AllCharts | side p=false} := (isOpen_discrete {false}).preimage cont_side
  have hsC : IsClosed {p : AllCharts | side p=false} := (isClosed_discrete {false}).preimage cont_side
  have hnC : IsClosed {p : AllCharts | ¬side p=false} := hsO.isClosed_compl
  have hw : Continuous (fun p : AllCharts => (fiber p).2.2) :=
    continuous_snd.comp (continuous_snd.comp cont_fiber)
  have hx : Continuous (fun p : AllCharts => (fiber p).1) := continuous_fst.comp cont_fiber
  have hy : Continuous (fun p : AllCharts => (fiber p).2.1) := continuous_fst.comp (continuous_snd.comp cont_fiber)
  have hT : ContinuousOn affineT YGoodSet := by
    unfold affineT
    apply ContinuousOn.if
    · simp [frontier,hsC.closure_eq,hsO.interior_eq]
    · exact cont_base.continuousOn
    · rw [hnC.closure_eq]
      exact cont_base.continuousOn.inv₀ (fun p hp => hp.1.1.resolve_left hp.2)
  have hK (n : ℕ) : ContinuousOn (fun p => if side p=false then (1:ℂ) else (base p)^n) YGoodSet := by
    apply ContinuousOn.if
    · simp [frontier,hsC.closure_eq,hsO.interior_eq]
    · exact continuous_const.continuousOn
    · exact (cont_base.pow n).continuousOn
  have hZ : ContinuousOn yChartZ YGoodSet := ((hK 2).mul hx.continuousOn).div hy.continuousOn (fun p hp => hp.2)
  have hW : ContinuousOn yChartW YGoodSet := ((hK 6).mul hw.continuousOn).div hy.continuousOn (fun p hp => hp.2)
  exact hT.prodMk (hZ.prodMk (hW.prodMk continuous_const.continuousOn))

theorem yGood_preimage : (Quot.mk glue) ⁻¹' finiteYDomain = {p | finiteYGood p} := by
  ext p
  constructor
  · rintro ⟨q,hq,hqp⟩
    exact (yGoodInvariant ((rel_iff_model_eq q p).mpr hqp)).mp hq
  · intro hp; exact ⟨p,hp,rfl⟩

abbrev YPreimage := (Quot.mk glue) ⁻¹' finiteYDomain
def yRestrictQuot : YPreimage → finiteYDomain := finiteYDomain.restrictPreimage (Quot.mk glue)
theorem yRestrictQuot_map : IsQuotientMap yRestrictQuot :=
  (isQuotientMap_quot_mk (r:=glue)).restrictPreimage_isOpen finiteYOpen
def yChooseGood (m : finiteYDomain) : YPreimage :=
  Classical.choose (yRestrictQuot_map.surjective m)
theorem yChooseGood_spec (m : finiteYDomain) : yRestrictQuot (yChooseGood m)=m :=
  Classical.choose_spec (yRestrictQuot_map.surjective m)
theorem yPreimage_good (p : YPreimage) : finiteYGood p.val := by
  have h := p.property
  change p.val ∈ (Quot.mk glue) ⁻¹' finiteYDomain at h
  rw [yGood_preimage] at h
  exact h
def yDescended (m : finiteYDomain) := yChartCoords (yChooseGood m).val
theorem yDescended_compute (p : YPreimage) : yDescended (yRestrictQuot p)=yChartCoords p.val := by
  apply yCoordInvariant
  · apply (rel_iff_model_eq _ _).2
    exact congrArg Subtype.val (yChooseGood_spec (yRestrictQuot p))
  · exact yPreimage_good _
theorem yDescendedContinuous : Continuous yDescended := by
  apply yRestrictQuot_map.continuous_iff.mpr
  have h : yDescended ∘ yRestrictQuot = YPreimage.restrict yChartCoords := by
    funext p; exact yDescended_compute p
  rw [h,← continuousOn_iff_continuous_restrict]
  change ContinuousOn yChartCoords ((Quot.mk glue) ⁻¹' finiteYDomain)
  rw [yGood_preimage]
  exact cont_yCoords
theorem yDescendedEquation (p : finiteYDomain) :
    (yDescended p).2.2.1=(yDescended p).2.1^3+((yDescended p).1^12-1)*(yDescended p).2.2.1^3 :=
  actualYEquation _ (yPreimage_good (yChooseGood p))

theorem yRepresentative (t z w : ℂ) (h : w=z^3+(t^12-1)*w^3) :
    ∃ p : AllCharts, finiteYGood p ∧ yChartCoords p=(t,z,w,0) := by
  by_cases ht : ‖t‖≤1
  · let v : Fiber := (z,1,w)
    have hv : v≠0 := by intro he; have hh := congrArg (fun z : Fiber => z.2.1) he; simp [v] at hh
    obtain ⟨u,hu,hn⟩ := normalizes v hv
    have he : eqn (b false t) v=0 := by simp [eqn,b,v]; linear_combination h
    let p : Chart false := ⟨(t,scale u v),by
      change ‖t‖≤1 ∧ ‖scale u v‖=1 ∧ eqn (b false t) (scale u v)=0
      exact ⟨ht,hn,by rw [homogeneous,he,mul_zero]⟩⟩
    refine ⟨Sum.inl p, ⟨Or.inl rfl,by simp [fiber,p,scale,v,hu]⟩,?_⟩
    simp [yChartCoords,affineT,yChartZ,yChartW,side,base,fiber,p,scale,v,hu]
  · have htn : t≠0 := by intro he; simp [he] at ht
    have hti : ‖t⁻¹‖≤1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ (le_of_lt (lt_of_not_ge ht))
    let v : Fiber := trans t (z,1,w)
    have hv : v≠0 := by
      intro he
      have hh := congrArg (fun z : Fiber => z.2.1) he
      simp [v,trans,htn] at hh
    obtain ⟨u,hu,hn⟩ := normalizes v hv
    have he : eqn (b true t⁻¹) v=0 := by
      change eqn (b true t⁻¹) (trans t (z,1,w))=0
      rw [trans_eqn _ htn]
      have hzero : eqn (b false t) (z,1,w)=0 := by simp [eqn,b]; linear_combination h
      rw [hzero,mul_zero]
    let p : Chart true := ⟨(t⁻¹,scale u v),by
      change ‖t⁻¹‖≤1 ∧ ‖scale u v‖=1 ∧ eqn (b true t⁻¹) (scale u v)=0
      exact ⟨hti,hn,by rw [homogeneous,he,mul_zero]⟩⟩
    refine ⟨Sum.inr p,⟨Or.inr (by simp [base,p,htn]),by simp [fiber,p,scale,v,trans,hu,htn]⟩,?_⟩
    simp [yChartCoords,affineT,yChartZ,yChartW,side,base,fiber,p,scale,v,trans,hu,htn]
    constructor <;> field_simp [htn,hu] <;> ring

theorem yDescended_surj (t z w : ℂ) (h : w=z^3+(t^12-1)*w^3) :
    ∃ m : finiteYDomain, yDescended m=(t,z,w,0) := by
  obtain ⟨p,hp,he⟩ := yRepresentative t z w h
  have hg : p ∈ YPreimage := by
    change p ∈ (Quot.mk glue) ⁻¹' finiteYDomain
    rw [yGood_preimage]; exact hp
  exact ⟨yRestrictQuot ⟨p,hg⟩,(yDescended_compute ⟨p,hg⟩).trans he⟩

#print axioms cont_yCoords
#print axioms yDescendedContinuous
#print axioms yDescendedEquation
#print axioms yRepresentative
#print axioms yDescended_surj
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def swapYW (p : Fiber) : Fiber := (p.1,p.2.2,p.2.1)
theorem swapYW_norm (p : Fiber) : ‖swapYW p‖=‖p‖ := by
  simp [swapYW,Prod.norm_def,max_comm ‖p.2.2‖ ‖p.2.1‖]
theorem phase_from_y_ratios (p q : Fiber) (hp : ‖p‖=1) (hq : ‖q‖=1)
    (hw : p.2.1≠0) (hw' : q.2.1≠0)
    (hx : p.1/p.2.1=q.1/q.2.1) (hy : p.2.2/p.2.1=q.2.2/q.2.1) :
    ∃ u : ℂ, ‖u‖=1 ∧ q=scale u p := by
  obtain ⟨u,hu,he⟩ := phase_from_ratios (swapYW p) (swapYW q)
    (by rw [swapYW_norm,hp]) (by rw [swapYW_norm,hq]) hw hw' hx hy
  refine ⟨u,hu,?_⟩
  have he' := congrArg swapYW he
  simpa [swapYW,scale] using he'

theorem eq_ycoords_rel {p q : AllCharts} (hp : finiteYGood p) (hq : finiteYGood q)
    (he : yChartCoords p=yChartCoords q) : rel p q := by
  have ht : affineT p=affineT q := congrArg Prod.fst he
  have hx : yChartZ p=yChartZ q := congrArg (fun a : C4 => a.2.1) he
  have hy : yChartW p=yChartW q := congrArg (fun a : C4 => a.2.2.1) he
  have hw := hp.2
  have hw' := hq.2
  by_cases hs : side p=side q
  · have hb : base p=base q := by
      by_cases hsp : side p=false
      · have hsq : side q=false := hs.symm.trans hsp
        simpa [affineT,hsp,hsq] using ht
      · have hsq : side q≠false := fun hh => hsp (hs.trans hh)
        simpa [affineT,hsp,hsq] using ht
    have ex : (fiber p).1/(fiber p).2.1=(fiber q).1/(fiber q).2.1 := by
      by_cases hsp : side p=false
      · have hsq : side q=false := hs.symm.trans hsp
        simpa [yChartZ,hsp,hsq] using hx
      · have hsq : side q≠false := fun hh => hsp (hs.trans hh)
        have h0 := hp.1.resolve_left hsp
        simp [yChartZ,hsp,hsq,← hb] at hx
        field_simp [h0,hw,hw'] at hx ⊢
        apply mul_left_cancel₀ (pow_ne_zero 2 h0)
        linear_combination hx
    have ey : (fiber p).2.2/(fiber p).2.1=(fiber q).2.2/(fiber q).2.1 := by
      by_cases hsp : side p=false
      · have hsq : side q=false := hs.symm.trans hsp
        simpa [yChartW,hsp,hsq] using hy
      · have hsq : side q≠false := fun hh => hsp (hs.trans hh)
        have h0 := hp.1.resolve_left hsp
        simp [yChartW,hsp,hsq,← hb] at hy
        field_simp [h0,hw,hw'] at hy ⊢
        apply mul_left_cancel₀ (pow_ne_zero 6 h0)
        linear_combination hy
    obtain ⟨u,hu,heq⟩ := phase_from_y_ratios _ _ (fiber_norm p) (fiber_norm q) hw hw' ex ey
    exact ⟨by simp [baseRel,hs,hb],u,hu,by simpa [adj,hs] using heq⟩
  · have hprod : base q * base p=1 := by
      by_cases hsp : side p=false
      · have hsq : side q≠false := fun hh => hs (hsp.trans hh.symm)
        have h0 := hq.1.resolve_left hsq
        have h : base p=(base q)⁻¹ := by simpa [affineT,hsp,hsq] using ht
        rw [h,mul_inv_cancel₀ h0]
      · have hsq : side q=false := by cases a : side p <;> cases b : side q <;> simp_all
        have h0 := hp.1.resolve_left hsp
        have h : (base p)⁻¹=base q := by simpa [affineT,hsp,hsq] using ht
        rw [← h,inv_mul_cancel₀ h0]
    have hnprod : ‖base q‖*‖base p‖=1 := by rw [← norm_mul,hprod,norm_one]
    have hn : ‖base p‖=1 := by
      have hle := base_norm p
      have hle' := base_norm q
      nlinarith [norm_nonneg (base p),norm_nonneg (base q),
        mul_nonneg (sub_nonneg.mpr hle') (norm_nonneg (base p))]
    have hn' : ‖base q‖=1 := by simpa [hn] using hnprod
    have hp0 : base p≠0 := by intro hh; rw [hh,norm_zero] at hn; norm_num at hn
    have hq0 : base q≠0 := by intro hh; rw [hh,norm_zero] at hn'; norm_num at hn'
    have hweight : ‖weight (base q) (fiber p)‖=1 := by
      simp [weight,Prod.norm_def,norm_mul,norm_pow,hn',← Prod.norm_def,fiber_norm]
    have hwy : (weight (base q) (fiber p)).2.1≠0 := by simp [weight,hq0,hw]
    have ex : (weight (base q) (fiber p)).1/(weight (base q) (fiber p)).2.1=(fiber q).1/(fiber q).2.1 := by
      by_cases hsp : side p=false
      · have hsq : side q≠false := fun hh => hs (hsp.trans hh.symm)
        simp [yChartZ,hsp,hsq] at hx
        simp [weight]
        field_simp [hq0,hw,hw'] at hx ⊢
        linear_combination (base q)^4 * hx
      · have hsq : side q=false := by cases a : side p <;> cases b : side q <;> simp_all
        have hb : (base p)⁻¹=base q := by simpa [affineT,hsp,hsq] using ht
        simp [yChartZ,hsp,hsq,← hb] at hx
        simp [weight,← hb]
        field_simp [hp0,hw,hw'] at hx ⊢
        linear_combination (base p)^4 * hx
    have ey : (weight (base q) (fiber p)).2.2/(weight (base q) (fiber p)).2.1=(fiber q).2.2/(fiber q).2.1 := by
      by_cases hsp : side p=false
      · have hsq : side q≠false := fun hh => hs (hsp.trans hh.symm)
        simp [yChartW,hsp,hsq] at hy
        simp [weight]
        field_simp [hq0,hw,hw'] at hy ⊢
        linear_combination hy
      · have hsq : side q=false := by cases a : side p <;> cases b : side q <;> simp_all
        have hb : (base p)⁻¹=base q := by simpa [affineT,hsp,hsq] using ht
        simp [yChartW,hsp,hsq,← hb] at hy
        simp [weight,← hb]
        field_simp [hp0,hw,hw'] at hy ⊢
        linear_combination hy
    obtain ⟨u,hu,heq⟩ := phase_from_y_ratios _ _ hweight (fiber_norm q) hwy hw' ex ey
    exact ⟨by simp [baseRel,hs,hn,hn',hprod],u,hu,by simpa [adj,hs] using heq⟩

theorem yDescended_injective : Function.Injective yDescended := by
  intro p q h
  have hr := eq_ycoords_rel (yPreimage_good (yChooseGood p)) (yPreimage_good (yChooseGood q)) h
  apply Subtype.ext
  have he := (rel_iff_model_eq _ _).mp hr
  exact (congrArg Subtype.val (yChooseGood_spec p)).symm.trans
    (he.trans (congrArg Subtype.val (yChooseGood_spec q)))

def YAffineSet : Set C4 := {z | z.2.2.1=z.2.1^3+(z.1^12-1)*z.2.2.1^3 ∧ z.2.2.2=0}
abbrev YAffine := YAffineSet
def yCoordMap (m : finiteYDomain) : YAffine :=
  ⟨yDescended m, yDescendedEquation m, rfl⟩
theorem yCoordMap_bij : Function.Bijective yCoordMap := by
  refine ⟨fun p q h => yDescended_injective (congrArg Subtype.val h),?_⟩
  intro z
  obtain ⟨m,hm⟩ := yDescended_surj z.val.1 z.val.2.1 z.val.2.2.1 z.property.1
  refine ⟨m,Subtype.ext ?_⟩
  change yDescended m=z.val
  rw [hm,← z.property.2]
theorem cont_yCoordMap : Continuous yCoordMap :=
  yDescendedContinuous.subtype_mk _
def yCoordEquiv : finiteYDomain ≃ YAffine := Equiv.ofBijective yCoordMap yCoordMap_bij

#print axioms eq_ycoords_rel
#print axioms yDescended_injective
#print axioms yCoordMap_bij
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff
def yFiber (z : YAffine) : Fiber := (z.val.2.1,1,z.val.2.2.1)
theorem yFiber_cont : Continuous yFiber := by unfold yFiber; fun_prop
theorem yFiber_nz (z : YAffine) : yFiber z≠0 := by
  intro he; have hh := congrArg (fun p : Fiber => p.2.1) he; simp [yFiber] at hh

def yFinitePart : Set YAffine := {z | ‖z.val.1‖≤1}
def yInfPart : Set YAffine := {z | 1≤‖z.val.1‖}
def yFiniteLift (z : yFinitePart) : Chart false :=
  ⟨(z.val.val.1,unitNorm (yFiber z.val)),by
    change ‖z.val.val.1‖≤1 ∧ ‖unitNorm (yFiber z.val)‖=1 ∧ _
    refine ⟨z.property,unitNorm_norm _ (yFiber_nz _),?_⟩
    unfold unitNorm
    rw [homogeneous]
    have he : eqn (b false z.val.val.1) (yFiber z.val)=0 := by
      simp [eqn,b,yFiber]
      linear_combination z.val.property.1
    rw [he,mul_zero]⟩
theorem cont_yFiniteLift : Continuous yFiniteLift := by
  apply Continuous.subtype_mk
  have h : Continuous (fun z : yFinitePart => yFiber z.val) := yFiber_cont.comp continuous_subtype_val
  have hn : Continuous (fun z : yFinitePart => unitNorm (yFiber z.val)) :=
    unitNorm_cont.comp_continuous h (fun z => yFiber_nz z.val)
  exact (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).prodMk hn

def yOuterFiber (z : YAffine) := trans z.val.1 (yFiber z)
theorem yOuterFiber_cont : ContinuousOn yOuterFiber yInfPart := by
  have ht : Continuous (fun z : YAffine => z.val.1) := continuous_fst.comp continuous_subtype_val
  have hc : ContinuousOn (fun z : YAffine => z.val.1⁻¹) yInfPart :=
    ht.continuousOn.inv₀ (fun z hz h => by change 1≤‖z.val.1‖ at hz; rw [h,norm_zero] at hz; norm_num at hz)
  unfold yOuterFiber trans
  exact ((hc.pow 4).mul (continuous_fst.comp yFiber_cont).continuousOn).prodMk
    (((hc.pow 6).mul (continuous_fst.comp (continuous_snd.comp yFiber_cont)).continuousOn).prodMk
      (continuous_snd.comp (continuous_snd.comp yFiber_cont)).continuousOn)
theorem yOuterFiber_nz (z : yInfPart) : yOuterFiber z.val≠0 := by
  have ht : 1≤‖z.val.val.1‖ := z.property
  have h0 : z.val.val.1≠0 := by intro h; rw [h,norm_zero] at ht; norm_num at ht
  intro he; have hh := congrArg (fun p : Fiber => p.2.1) he
  simp [yOuterFiber,trans,yFiber,h0] at hh

def yInfLift (z : yInfPart) : Chart true :=
  ⟨(z.val.val.1⁻¹,unitNorm (yOuterFiber z.val)),by
    have ht : 1≤‖z.val.val.1‖ := z.property
    have h0 : z.val.val.1≠0 := by intro h; rw [h,norm_zero] at ht; norm_num at ht
    change ‖z.val.val.1⁻¹‖≤1 ∧ ‖unitNorm (yOuterFiber z.val)‖=1 ∧ _
    refine ⟨by rw [norm_inv]; exact inv_le_one_of_one_le₀ ht,unitNorm_norm _ (yOuterFiber_nz _),?_⟩
    unfold unitNorm yOuterFiber
    rw [homogeneous,trans_eqn _ h0]
    have he : eqn (b false z.val.val.1) (yFiber z.val)=0 := by
      simp [eqn,b,yFiber]; linear_combination z.val.property.1
    rw [he,mul_zero,mul_zero]⟩
theorem cont_yInfLift : Continuous yInfLift := by
  apply Continuous.subtype_mk
  have h0 (z : yInfPart) : z.val.val.1≠0 := by
    have ht : 1≤‖z.val.val.1‖ := z.property
    intro h; rw [h,norm_zero] at ht; norm_num at ht
  have h : Continuous (fun z : yInfPart => yOuterFiber z.val) :=
    continuousOn_iff_continuous_restrict.mp yOuterFiber_cont
  have hn : Continuous (fun z : yInfPart => unitNorm (yOuterFiber z.val)) :=
    unitNorm_cont.comp_continuous h (fun z => yOuterFiber_nz z)
  exact (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).inv₀ h0)).prodMk hn

#print axioms yCoordMap_bij
#print axioms cont_yFiniteLift
#print axioms cont_yInfLift
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def yFinitePre (z : yFinitePart) : YPreimage := ⟨Sum.inl (yFiniteLift z),by
  change Sum.inl (yFiniteLift z) ∈ (Quot.mk glue) ⁻¹' finiteYDomain
  rw [yGood_preimage]
  change finiteYGood _
  refine ⟨Or.inl rfl,?_⟩
  have hu := normScale_nz _ (yFiber_nz z.val)
  simpa [fiber,yFiniteLift,unitNorm,scale,yFiber] using hu⟩

def yInfPre (z : yInfPart) : YPreimage := ⟨Sum.inr (yInfLift z),by
  change Sum.inr (yInfLift z) ∈ (Quot.mk glue) ⁻¹' finiteYDomain
  rw [yGood_preimage]
  change finiteYGood _
  have hz : z.val.val.1≠0 := by
    have ht : 1≤‖z.val.val.1‖ := z.property
    intro h; rw [h,norm_zero] at ht; norm_num at ht
  have hu := normScale_nz _ (yOuterFiber_nz z)
  exact ⟨Or.inr (by simp [base,yInfLift,hz]),by
    change (‖yOuterFiber z.val‖:ℂ)⁻¹ * (z.val.val.1⁻¹^6*1)≠0
    exact mul_ne_zero hu (mul_ne_zero (pow_ne_zero _ (inv_ne_zero hz)) one_ne_zero)⟩⟩

theorem yFinite_compute (z : yFinitePart) : yChartCoords (yFinitePre z).val=z.val.val := by
  have hu := normScale_nz _ (yFiber_nz z.val)
  have hz := z.val.property.2
  let u : ℂ := (‖yFiber z.val‖:ℂ)⁻¹
  change (z.val.val.1, (if false=false then 1 else z.val.val.1^2)*(u*z.val.val.2.1)/(u*1),
    (if false=false then 1 else z.val.val.1^6)*(u*z.val.val.2.2.1)/(u*1),0)=z.val.val
  simp only [if_true,one_mul,mul_one,mul_div_cancel_left₀ _ hu]
  change u≠0 at hu
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change u*z.val.val.2.1/u=z.val.val.2.1
      field_simp
    · apply Prod.ext
      · change u*z.val.val.2.2.1/u=z.val.val.2.2.1
        field_simp
      · exact hz.symm

theorem yInf_compute (z : yInfPart) : yChartCoords (yInfPre z).val=z.val.val := by
  have hu := normScale_nz _ (yOuterFiber_nz z)
  have hz := z.val.property.2
  have ht : z.val.val.1≠0 := by
    have he : 1≤‖z.val.val.1‖ := z.property
    intro h; rw [h,norm_zero] at he; norm_num at he
  let u : ℂ := (‖yOuterFiber z.val‖:ℂ)⁻¹
  change (z.val.val.1⁻¹⁻¹,
    (if true=false then 1 else z.val.val.1⁻¹^2)*(u*(z.val.val.1⁻¹^4*z.val.val.2.1))/(u*(z.val.val.1⁻¹^6*1)),
    (if true=false then 1 else z.val.val.1⁻¹^6)*(u*z.val.val.2.2.1)/(u*(z.val.val.1⁻¹^6*1)),0)=z.val.val
  simp only [inv_inv,Bool.true_eq_false,if_false,mul_one]
  change u≠0 at hu
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change z.val.val.1⁻¹^2*(u*(z.val.val.1⁻¹^4*z.val.val.2.1))/(u*z.val.val.1⁻¹^6)=z.val.val.2.1
      field_simp [ht,hu] <;> ring
    · apply Prod.ext
      · change z.val.val.1⁻¹^6*(u*z.val.val.2.2.1)/(u*z.val.val.1⁻¹^6)=z.val.val.2.2.1
        field_simp [ht,hu] <;> ring
      · exact hz.symm

theorem yFinite_inverse (z : yFinitePart) : yCoordEquiv.symm z.val=yRestrictQuot (yFinitePre z) := by
  apply yCoordEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact ((yDescended_compute (yFinitePre z)).trans (yFinite_compute z)).symm

theorem yInf_inverse (z : yInfPart) : yCoordEquiv.symm z.val=yRestrictQuot (yInfPre z) := by
  apply yCoordEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact ((yDescended_compute (yInfPre z)).trans (yInf_compute z)).symm

theorem cont_yFinitePre : Continuous yFinitePre :=
  (continuous_inl.comp cont_yFiniteLift).subtype_mk _
theorem cont_yInfPre : Continuous yInfPre :=
  (continuous_inr.comp cont_yInfLift).subtype_mk _

theorem cont_yCoordInverse : Continuous yCoordEquiv.symm := by
  have hfinite : ContinuousOn yCoordEquiv.symm yFinitePart := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he : yFinitePart.restrict yCoordEquiv.symm=yRestrictQuot ∘ yFinitePre := by
      funext z; exact yFinite_inverse z
    rw [he]
    exact yRestrictQuot_map.continuous.comp cont_yFinitePre
  have hinf : ContinuousOn yCoordEquiv.symm yInfPart := by
    apply continuousOn_iff_continuous_restrict.mpr
    have he : yInfPart.restrict yCoordEquiv.symm=yRestrictQuot ∘ yInfPre := by
      funext z; exact yInf_inverse z
    rw [he]
    exact yRestrictQuot_map.continuous.comp cont_yInfPre
  have hc : Continuous (fun z : YAffine => ‖z.val.1‖) := (continuous_fst.comp continuous_subtype_val).norm
  have hf : IsClosed yFinitePart := isClosed_le hc continuous_const
  have hi : IsClosed yInfPart := isClosed_le continuous_const hc
  have hu : yFinitePart ∪ yInfPart = Set.univ := by
    ext z
    exact iff_of_true (le_total ‖z.val.1‖ 1) trivial
  have h := hfinite.union_isClosed hf hi hinf
  rw [hu] at h
  exact continuous_iff_continuousOn_univ.mpr h

def actualYHomeo : finiteYDomain ≃ₜ YAffine where
  toEquiv := yCoordEquiv
  continuous_toFun := cont_yCoordMap
  continuous_invFun := cont_yCoordInverse

#print axioms yFinite_inverse
#print axioms yInf_inverse
#print axioms cont_yCoordInverse
#print axioms actualYHomeo
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def twistY (e : Bool) : ℂ := if e then -Complex.I else Complex.I
def twistFiber (e : Bool) (p : Fiber) : Fiber := (-p.1,twistY e*p.2.1,p.2.2)
theorem twistY_sq (e : Bool) : (twistY e)^2=-1 := by cases e <;> simp [twistY,Complex.I_sq]
theorem twistY_norm (e : Bool) : ‖twistY e‖=1 := by cases e <;> simp [twistY]
theorem twistY_invprod (e : Bool) : twistY (!e)*twistY e=1 := by
  cases e <;> simp [twistY,← pow_two,Complex.I_sq]
theorem twist_norm (e : Bool) (p : Fiber) : ‖twistFiber e p‖=‖p‖ := by
  simp [twistFiber,Prod.norm_def,norm_mul,twistY_norm]
theorem twist_twice (e : Bool) (p : Fiber) : twistFiber (!e) (twistFiber e p)=p := by
  rcases p with ⟨x,y,w⟩
  simp [twistFiber,← mul_assoc,twistY_invprod]
theorem twist_equation (e side : Bool) (t : ℂ) (p : Fiber) :
    eqn (b (!side) t) (twistFiber e p)= -eqn (b side t) p := by
  have h : b (!side) t = -b side t := by cases side <;> simp [b] <;> ring
  simp [eqn,twistFiber,h,mul_pow,twistY_sq]
  ring
theorem twist_scale (e : Bool) (u : ℂ) (p : Fiber) :
    twistFiber e (scale u p)=scale u (twistFiber e p) := by simp [twistFiber,scale,mul_left_comm]
theorem twist_weight (e : Bool) (t : ℂ) (p : Fiber) :
    twistFiber e (weight t p)=weight t (twistFiber e p) := by simp [twistFiber,weight,mul_left_comm]

def swapChartE (e side : Bool) (p : Chart side) : Chart (!side) :=
  ⟨(p.val.1,twistFiber e p.val.2),by
    change ‖p.val.1‖≤1 ∧ ‖twistFiber e p.val.2‖=1 ∧
      eqn (b (!side) p.val.1) (twistFiber e p.val.2)=0
    rw [twist_norm,twist_equation,p.property.2.2,neg_zero]
    exact ⟨p.property.1,p.property.2.1,rfl⟩⟩
def swapRepE (e : Bool) : AllCharts → AllCharts
  | Sum.inl p => Sum.inr (swapChartE e false p)
  | Sum.inr p => Sum.inl (swapChartE e true p)

@[simp] theorem swapRepE_side (e : Bool) (p : AllCharts) : side (swapRepE e p)=!side p := by cases p <;> rfl
@[simp] theorem swapRepE_base (e : Bool) (p : AllCharts) : base (swapRepE e p)=base p := by cases p <;> rfl
@[simp] theorem swapRepE_fiber (e : Bool) (p : AllCharts) : fiber (swapRepE e p)=twistFiber e (fiber p) := by cases p <;> rfl

theorem swapRepE_inverse (e : Bool) (p : AllCharts) : swapRepE (!e) (swapRepE e p)=p := by
  cases p with
  | inl p =>
    change Sum.inl (swapChartE (!e) true (swapChartE e false p)) = Sum.inl p
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl (twist_twice e p.val.2)
  | inr p =>
    change Sum.inr (swapChartE (!e) false (swapChartE e true p)) = Sum.inr p
    congr 1
    apply Subtype.ext
    exact Prod.ext rfl (twist_twice e p.val.2)

theorem swapRepE_cont (e : Bool) : Continuous (swapRepE e) := by
  apply continuous_sum_dom.mpr
  have hc (s : Bool) : Continuous (swapChartE e s) := by
    apply Continuous.subtype_mk
    unfold twistFiber
    fun_prop
  exact ⟨continuous_inr.comp (hc false),continuous_inl.comp (hc true)⟩

theorem swapRel (e : Bool) {p q : AllCharts} (hr : rel p q) :
    rel (swapRepE e p) (swapRepE e q) := by
  obtain ⟨hb,u,hu,hf⟩ := hr
  have hside : side (swapRepE e p)=side (swapRepE e q) ↔ side p=side q := by simp
  refine ⟨?_,u,hu,?_⟩
  · simpa [baseRel,hside] using hb
  · by_cases hs : side p=side q
    · have h' := hside.mpr hs
      rw [adj,if_pos h'] 
      rw [adj,if_pos hs] at hf
      simp [hf,twist_scale]
    · have h' := fun hh => hs (hside.mp hh)
      rw [adj,if_neg h']
      rw [adj,if_neg hs] at hf
      simp [hf,twist_scale,twist_weight]

def swapModel (e : Bool) : Model → Model :=
  Quot.lift (fun p => Quot.mk glue (swapRepE e p))
    (fun p q h => (rel_iff_model_eq _ _).mp (swapRel e (glue_rel h)))

theorem swapModel_compute (e : Bool) (p : AllCharts) :
    swapModel e (Quot.mk glue p)=Quot.mk glue (swapRepE e p) := rfl
theorem swapModel_inverse (e : Bool) (m : Model) :
    swapModel (!e) (swapModel e m)=m := by
  refine Quot.inductionOn m ?_
  intro p
  rw [swapModel_compute,swapModel_compute,swapRepE_inverse]
theorem swapModel_cont (e : Bool) : Continuous (swapModel e) := by
  apply (isQuotientMap_quot_mk (r:=glue)).continuous_iff.mpr
  exact (isQuotientMap_quot_mk (r:=glue)).continuous.comp (swapRepE_cont e)
def swapHomeo : Model ≃ₜ Model where
  toFun := swapModel false
  invFun := swapModel true
  left_inv := swapModel_inverse false
  right_inv := swapModel_inverse true
  continuous_toFun := swapModel_cont false
  continuous_invFun := swapModel_cont true

#print axioms swapRel
#print axioms swapHomeo
end ThomasYauCompact

namespace ThomasYauCompact
open Set Topology
local instance : T2Space Model := actualModel_hausdorff

def infinityAffineDomain : Set Model := swapHomeo ⁻¹' finiteAffineDomain
def infinityYDomain : Set Model := swapHomeo ⁻¹' finiteYDomain
theorem infinityAffineOpen : IsOpen infinityAffineDomain := finiteAffineOpen.preimage swapHomeo.continuous
theorem infinityYOpen : IsOpen infinityYDomain := finiteYOpen.preimage swapHomeo.continuous
def infinityAffineHomeo : infinityAffineDomain ≃ₜ Affine :=
  (swapHomeo.subtype (fun _ => Iff.rfl)).trans actualAffineHomeo
def infinityYHomeo : infinityYDomain ≃ₜ YAffine :=
  (swapHomeo.subtype (fun _ => Iff.rfl)).trans actualYHomeo

theorem full_four_chart_cover :
    (finiteAffineDomain ∪ finiteYDomain) ∪ (infinityAffineDomain ∪ infinityYDomain) = Set.univ := by
  ext m
  obtain ⟨p,rfl⟩ := (isQuotientMap_quot_mk (r:=glue)).surjective m
  refine iff_of_true ?_ trivial
  by_cases h : side p=false ∨ base p≠0
  · exact Or.inl (finiteBase_covered p h)
  · have hs : side p=true := by cases h' : side p <;> simp_all
    have hin : side (swapRepE false p)=false ∨ base (swapRepE false p)≠0 := by simp [hs]
    rcases finiteBase_covered (swapRepE false p) hin with hw|hy
    · exact Or.inr (Or.inl (show swapHomeo (Quot.mk glue p) ∈ finiteAffineDomain from hw))
    · exact Or.inr (Or.inr (show swapHomeo (Quot.mk glue p) ∈ finiteYDomain from hy))

theorem infinityCoordinates_on_true (p : Chart true) :
    affineCoords (swapRepE false (Sum.inr p)) =
      (p.val.1, -p.val.2.1/p.val.2.2.2, Complex.I*p.val.2.2.1/p.val.2.2.2,0) := by
  simp [affineCoords,affineT,affineX,affineY,base,side,fiber,swapRepE,swapChartE,twistFiber,twistY]

theorem infinityYCoordinates_on_true (p : Chart true) :
    yChartCoords (swapRepE false (Sum.inr p)) =
      (p.val.1, -p.val.2.1/(Complex.I*p.val.2.2.1),p.val.2.2.2/(Complex.I*p.val.2.2.1),0) := by
  simp [yChartCoords,affineT,yChartZ,yChartW,base,side,fiber,swapRepE,swapChartE,twistFiber,twistY]

#print axioms infinityAffineHomeo
#print axioms infinityYHomeo
#print axioms full_four_chart_cover
#print axioms infinityCoordinates_on_true
#print axioms infinityYCoordinates_on_true
end ThomasYauCompact
