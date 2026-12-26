import K3CuspOnePoint
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
open scoped Topology
noncomputable section
open Set Filter Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal
namespace ThomasYauCuspChart

def cuspT (p : ℂ × ℂ) : ℂ := (1+p.2^2-p.1^3)^((12:ℂ)⁻¹)
def cuspDomain : Set (ℂ × ℂ) := {p | 0<(1+p.2^2-p.1^3).re}
def cuspXy (p : ZeroW) : ℂ × ℂ := p.val.2
def cuspGraph (p : ℂ × ℂ) : ZeroW := ⟨(cuspT p,p),by
  unfold fW cuspT
  rw [Complex.cpow_ofNat_inv_pow]
  ring⟩
theorem cuspDomain_open : IsOpen cuspDomain := by
  unfold cuspDomain
  exact isOpen_lt continuous_const (Complex.continuous_re.comp (by fun_prop))
theorem cuspDomain_zero : (0:ℂ × ℂ)∈cuspDomain := by norm_num [cuspDomain]
theorem cuspGraph_zero : (cuspGraph (0:ℂ × ℂ)).val=(1,0,0) := by
  simp [cuspGraph,cuspT,Complex.one_cpow]
theorem cuspT_diff (p : ℂ × ℂ) (hp : p∈cuspDomain) :
    DifferentiableAt ℂ cuspT p := by
  unfold cuspT
  have h : DifferentiableAt ℂ (fun p : ℂ × ℂ => 1+p.2^2-p.1^3) p := by fun_prop
  exact h.cpow_const (Or.inl hp)
theorem cuspGraph_cont (p : ℂ × ℂ) (hp : p∈cuspDomain) : ContinuousAt cuspGraph p := by
  apply tendsto_subtype_rng.mpr
  exact ((cuspT_diff p hp).continuousAt.prodMk continuous_id.continuousAt)
theorem cuspGraph_right_inv (p : ZeroW)
    (ha : -(Real.pi/12)<p.val.1.arg) (hb : p.val.1.arg≤Real.pi/12) :
    cuspGraph (cuspXy p)=p := by
  apply Subtype.ext
  have he : 1+p.val.2.2^2-p.val.2.1^3=p.val.1^12 := by
    have h := p.property
    unfold fW at h
    linear_combination h
  change (cuspT p.val.2,p.val.2)=p.val
  have h : cuspT p.val.2=p.val.1 := by
    unfold cuspT
    rw [he]
    exact Complex.pow_cpow_ofNat_inv ha hb
  exact Prod.ext h rfl
theorem cuspXy_left_inv (p : ℂ × ℂ) : cuspXy (cuspGraph p)=p := rfl
theorem cuspGraph_fibre (p : ℂ × ℂ) : cuspT p=1 ↔ p.2^2=p.1^3 := by
  constructor
  · intro h
    have he := congrArg (fun z:ℂ => z^12) h
    change (cuspT p)^12=(1:ℂ)^12 at he
    unfold cuspT at he
    rw [Complex.cpow_ofNat_inv_pow,one_pow] at he
    linear_combination he
  · intro h; simp [cuspT,h,Complex.one_cpow]
theorem cuspT_ne_zero (p : ℂ × ℂ) (hp : p∈cuspDomain) : cuspT p≠0 := by
  intro h
  have he := congrArg (fun z:ℂ=>z^12) h
  change (cuspT p)^12=(0:ℂ)^12 at he
  unfold cuspT at he
  rw [Complex.cpow_ofNat_inv_pow,zero_pow (by norm_num : 12≠0)] at he
  have hpos := hp
  change 0<(1+p.2^2-p.1^3).re at hpos
  rw [he,Complex.zero_re] at hpos
  exact lt_irrefl _ hpos
def residueCoeff (k : ℂ) (p : ℂ × ℂ) : ℂ := -k/(12*(cuspT p)^11)
theorem residueCoeff_at_zero (k : ℂ) : residueCoeff k 0= -k/12 := by
  simp [residueCoeff,cuspT,Complex.one_cpow]
theorem residueCoeff_diff (k : ℂ) (p : ℂ × ℂ) (hp : p∈cuspDomain) :
    DifferentiableAt ℂ (residueCoeff k) p := by
  unfold residueCoeff
  have h : DifferentiableAt ℂ (fun p => 12*(cuspT p)^11) p := ((cuspT_diff p hp).pow 11).const_mul 12
  have hnum : DifferentiableAt ℂ (fun _ : ℂ × ℂ => -k) p := differentiableAt_const _
  have hn : (12:ℂ)*(cuspT p)^11 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (cuspT_ne_zero p hp))
  have hd := hnum.mul (h.inv hn)
  simpa only [div_eq_mul_inv] using hd
#print axioms cuspGraph_right_inv
#print axioms cuspGraph_fibre
#print axioms residueCoeff_diff
end ThomasYauCuspChart
