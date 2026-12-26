import K3ActualCapGlue
open scoped Topology
noncomputable section
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive ThomasYauCuspChart
namespace ThomasYauInner

def outerW (R : ℝ) : Set ℂ := {w | R≤‖w‖}
def outerCurve (c s R : ℝ) : Set (Scaled c s) := {p | R^2≤‖p.val.1‖}
def ratioX (c s : ℝ) (x : ℂ) : ℂ :=
  (1+(c:ℂ)*(s:ℂ)^2/x)*(1+(s:ℂ)^4/x^2)

theorem ratioX_square (c s : ℝ) (w : ℂ) : ratioX c s (w^2)=annulusRatio c s w := by
  unfold ratioX annulusRatio
  ring

theorem outerW_good (c s R : ℝ) (hc : c∈Icc (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4)
    (w : ℂ) (hw : w∈outerW R) : w∈annulusGood c s := by
  have hw0 : 0<‖w‖ := hR.trans_le hw
  apply annulusGood_small c s hc w (norm_pos_iff.mp hw0)
  rw [norm_div,norm_pow,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (div_le_iff₀ (sq_pos_of_pos hw0)).mpr
  have hh : R^2≤‖w‖^2 := by gcongr; exact hw
  linarith

def outerParam (c s R : ℝ) (hc : 0<c) (hR : 0<R) (w : outerW R) : outerCurve c s R := by
  have hw0 : w.val≠0 := norm_pos_iff.mp (hR.trans_le w.property)
  refine ⟨annulusLift c s hc w.val,?_⟩
  change R^2≤‖(annulusLift c s hc w.val).val.1‖
  rw [annulusLift,dif_pos hw0]
  change R^2≤‖w.val^2‖
  rw [norm_pow]
  gcongr
  exact w.property

theorem outerParam_val (c s R : ℝ) (hc : 0<c) (hR : 0<R) (w : outerW R) :
    (outerParam c s R hc hR w).val.val=scaledGraph c s w.val := by
  have hw0 : w.val≠0 := norm_pos_iff.mp (hR.trans_le w.property)
  simp [outerParam,annulusLift,hw0,scaledGraph]

theorem outerParam_bij (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    Function.Bijective (outerParam c s R hc.1 hR) := by
  constructor
  · intro u v huv
    have h := congrArg (fun z : outerCurve c s R => z.val.val) huv
    change (outerParam c s R hc.1 hR u).val.val=(outerParam c s R hc.1 hR v).val.val at h
    rw [outerParam_val,outerParam_val] at h
    have hx : u.val^2=v.val^2 := congrArg Prod.fst h
    have hy : annulusY c s u.val=annulusY c s v.val := congrArg Prod.snd h
    have hxy : (u.val-v.val)*(u.val+v.val)=0 := by linear_combination hx
    rcases mul_eq_zero.mp hxy with hxy|hxy
    · exact Subtype.ext (sub_eq_zero.mp hxy)
    · have hv : v.val= -u.val := by linear_combination hxy
      rw [hv,annulusY_neg] at hy
      exact False.elim (annulusY_ne_zero c s u.val (outerW_good c s R ⟨hc.1.le,hc.2.le⟩ hR hss _ u.property) (by linear_combination hy/2))
  · intro p
    let w := root p.val.val.1
    have hx : w^2=p.val.val.1 := root_sq _
    have hw : w∈outerW R := by
      change R≤‖w‖
      have h := p.property
      change R^2≤‖p.val.val.1‖ at h
      rw [← hx,norm_pow] at h
      exact (sq_le_sq₀ hR.le (norm_nonneg w)).mp h
    have hgood := outerW_good c s R ⟨hc.1.le,hc.2.le⟩ hR hss w hw
    have hy : p.val.val.2^2=(w^2+(c:ℂ)*(s:ℂ)^2)*(w^4+(s:ℂ)^4) := by
      rw [show w^4=(w^2)^2 by ring,hx]; exact p.val.property
    rcases scaled_fibre_two_sheets c s w p.val.val.2 hgood hy with hh|hh
    · refine ⟨⟨w,hw⟩,?_⟩
      apply Subtype.ext; apply Subtype.ext
      rw [outerParam_val]
      exact Prod.ext hx hh.symm
    · have hw' : -w∈outerW R := by simpa [outerW,norm_neg] using hw
      refine ⟨⟨-w,hw'⟩,?_⟩
      apply Subtype.ext; apply Subtype.ext
      rw [outerParam_val]
      exact Prod.ext (by change (-w)^2=p.val.val.1; rw [← hx]; ring) hh.symm

theorem outerParam_cont (c s R : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hR : 0<R) (hss : s^2≤R^2/4) :
    Continuous (outerParam c s R hc.1 hR) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  have hh : ContinuousOn (scaledGraph c s) (outerW R) :=
    (continuousOn_id.pow 2).prodMk ((annulusY_smooth c s).continuousOn.mono
      (fun w hw => outerW_good c s R ⟨hc.1.le,hc.2.le⟩ hR hss w hw))
  exact (continuousOn_iff_continuous_restrict.mp hh).congr (fun w => (outerParam_val c s R hc.1 hR w).symm)

#print axioms outerParam_bij
#print axioms outerParam_cont
end ThomasYauInner
