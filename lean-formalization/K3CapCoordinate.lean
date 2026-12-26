import K3GlobalFamily
open scoped Topology
noncomputable section
open Set Topology
open ThomasYauCompact ThomasYauK3IFT ThomasYauModelLocal ThomasYauCuspFiber
open ThomasYauCuspOnePoint ThomasYauTransitions
namespace ThomasYauCuspChart
local instance : T2Space Model := actualModel_hausdorff

def rawCuspModel (w : ℂ) : Model :=
  (actualWZeroHomeo.symm (cuspGraph (w^2,w^3))).val
theorem rawCusp_W (w : ℂ) :
    (actualWZeroHomeo (actualWZeroHomeo.symm (cuspGraph (w^2,w^3)))).val=(1,w^2,w^3) := by
  rw [actualWZeroHomeo.apply_symm_apply]
  have he : cuspT (w^2,w^3)=1 := (cuspGraph_fibre _).mpr (by simp; ring)
  exact Prod.ext he rfl
theorem rawCusp_fibre (w : ℂ) : rawCuspModel w∈actualCuspFiber 1 := by
  rw [← ThomasYauK3Projection.actual_fibre]
  change ThomasYauK3Projection.projection ((actualWZeroHomeo.symm (cuspGraph (w^2,w^3))).val)=(1:ℂ)
  rw [ThomasYauK3Projection.projection_W_chart,rawCusp_W]
theorem rawCusp_finiteY (w : ℂ) (hw : w≠0) : rawCuspModel w∈finiteYDomain := by
  let m : finiteAffineDomain := actualWZeroHomeo.symm (cuspGraph (w^2,w^3))
  obtain ⟨p,hp,he⟩ := m.property
  have hp' : p∈PreimageGood := by change Quot.mk glue p∈finiteAffineDomain; rw [he]; exact m.property
  have h1 : restrictQuot ⟨p,hp'⟩=m := Subtype.ext he
  have h2 := wChart_on_rep ⟨p,hp'⟩
  rw [h1,rawCusp_W] at h2
  have hy : affineY p≠0 := by
    have hy' : w^3=affineY p := congrArg (fun z : E => z.2.2) h2
    rw [← hy']; exact pow_ne_zero _ hw
  have hfy : (fiber p).2.1≠0 := by
    intro hz
    exact hy (by simp [affineY,hz])
  change m.val∈finiteYDomain
  rw [← he]
  exact ⟨p,⟨hp.1,hfy⟩,rfl⟩

theorem rawCusp_Y (w : ℂ) (hw : w≠0) :
    (actualYZeroHomeo ⟨rawCuspModel w,rawCusp_finiteY w hw⟩).val=(1,w⁻¹,w⁻¹^3) := by
  have he := actual_quotient_W_Y (rawCuspModel w)
    (actualWZeroHomeo.symm (cuspGraph (w^2,w^3))).property (rawCusp_finiteY w hw)
  change (actualYZeroHomeo ⟨rawCuspModel w,rawCusp_finiteY w hw⟩).val =
    wToY (actualWZeroHomeo (actualWZeroHomeo.symm (cuspGraph (w^2,w^3)))).val at he
  rw [rawCusp_W] at he
  rw [he]
  simp [wToY,inv_pow]
  field_simp [hw] <;> ring

def rawCuspSmooth (w : ℂ) (hw : w≠0) : cuspSmoothSubset 1 := ⟨rawCuspModel w,by
  let m : finiteYDomain := ⟨rawCuspModel w,rawCusp_finiteY w hw⟩
  refine ⟨m,?_,rfl⟩
  have h := rawCusp_Y w hw
  exact congrArg Prod.fst h⟩

theorem rawCusp_smooth_coord (w : ℂ) (hw : w≠0) :
    actualCuspSmoothHomeo 1 (by norm_num) (rawCuspSmooth w hw)=w⁻¹ := by
  have he := rawCusp_Y w hw
  change (actualYZeroHomeo ⟨rawCuspModel w,rawCusp_finiteY w hw⟩).val.2.1=w⁻¹
  exact congrArg (fun z : E => z.2.1) he

theorem rawCusp_smoothEmbedding (w : ℂ) (hw : w≠0) :
    (smoothEmbedding 1 (by norm_num) w⁻¹).val=rawCuspModel w := by
  unfold smoothEmbedding
  change ((actualCuspSmoothHomeo 1 (by norm_num)).symm w⁻¹).val=_
  rw [← rawCusp_smooth_coord w hw,(actualCuspSmoothHomeo 1 (by norm_num)).symm_apply_apply]
  rfl

#print axioms rawCusp_fibre
#print axioms rawCusp_smoothEmbedding
end ThomasYauCuspChart
