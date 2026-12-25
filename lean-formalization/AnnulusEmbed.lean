import AnnulusCutoff
noncomputable section
open Set
namespace ThomasYauPrimitive
theorem annulusGraph_inj {y : ℂ→ℂ} {S : Set ℂ}
    (h : ∀ w∈S, ‖y w-w^3‖ < ‖w^3‖) :
    InjOn (fun w : ℂ => (w^2,y w)) S := by
  intro u hu v hv he
  have hx : u^2=v^2 := congrArg Prod.fst he
  have hy : y u=y v := congrArg Prod.snd he
  have hr : (u-v)*(u+v)=0 := by linear_combination hx
  rcases mul_eq_zero.mp hr with hd|hs
  · exact sub_eq_zero.mp hd
  have huv : v = -u := by linear_combination hs
  have hu' := h u hu
  have hv' := h v hv
  rw [← hy,huv,neg_pow] at hv'
  have hs' : (y u-u^3)-(y u-(-u^3))= -(2*u^3) := by ring
  have htri := norm_sub_le (y u-u^3) (y u-(-u^3))
  rw [hs',norm_neg,norm_mul,Complex.norm_ofNat] at htri
  norm_num at hv'
  simp only [sub_neg_eq_add, norm_pow] at htri hu' hv'
  linarith
#print axioms annulusGraph_inj
end ThomasYauPrimitive
