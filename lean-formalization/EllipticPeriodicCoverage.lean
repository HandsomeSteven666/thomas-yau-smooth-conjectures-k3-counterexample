import EllipticPeriodicGrid
open scoped Topology
open Set Topology Classical
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem gridAffine_cover (p : ℝ×ℝ) (h : p∈Icc (0:ℝ) 2 ×ˢ Icc (0:ℝ) 2) :
    ∃ f : FaceLabel, ∃ x : triangleSimplex, gridAffine f x=p := by
  obtain ⟨⟨hx0,hx2⟩,⟨hy0,hy2⟩⟩ := h
  by_cases hx : p.1≤1
  · by_cases hy : p.2≤1
    · by_cases hd : p.1≤p.2
      · refine ⟨(some 0,false),⟨(p.2-p.1,p.1),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners]
      · refine ⟨(some 1,true),⟨(p.1-p.2,p.2),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners]
    · by_cases hd : p.2≤1+p.1
      · refine ⟨(none,false),⟨(1-p.1,1+p.1-p.2),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners]; ring
      · refine ⟨(some 2,false),⟨(p.1,2-p.2),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]; ring
  · by_cases hy : p.2≤1
    · by_cases hd : p.2≤p.1-1
      · refine ⟨(some 2,true),⟨(2-p.1,p.2),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide]; ring
      · refine ⟨(none,true),⟨(p.1-1,p.2-p.1+1),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners]; ring
    · by_cases hd : p.2≤p.1
      · refine ⟨(some 0,true),⟨(p.1-p.2,2-p.1),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners] <;> ring
      · refine ⟨(some 1,false),⟨(p.2-p.1,2-p.2),?_⟩,?_⟩
        · simp only [triangleSimplex,mem_setOf_eq,Prod.fst,Prod.snd]; exact ⟨by linarith,by linarith,by linarith⟩
        · apply Prod.ext <;> simp [gridAffine,gridCorners] <;> ring

def periodicGridMap : EightTriangles→PeriodicTorus := fun z => periodicGridPoint z.1 z.2

theorem periodicGridMap_cont : Continuous periodicGridMap := continuous_sigma periodicGridPoint_cont

theorem periodicGridMap_surj : Function.Surjective periodicGridMap := by
  rintro ⟨p,q⟩
  haveI : Fact ((0:ℝ)<2) := ⟨by norm_num⟩
  obtain ⟨x,hx,hxp⟩ := AddCircle.eq_coe_Ico p
  obtain ⟨y,hy,hyq⟩ := AddCircle.eq_coe_Ico q
  obtain ⟨f,z,hz⟩ := gridAffine_cover (x,y) ⟨⟨hx.1,hx.2.le⟩,⟨hy.1,hy.2.le⟩⟩
  refine ⟨⟨f,z⟩,?_⟩
  change periodicPair (gridAffine f z)=(p,q)
  rw [hz]
  exact Prod.ext hxp hyq

theorem periodicGridMap_respects_reference (x y : EightTriangles)
    (h : referenceFaceSetoid.r x y) : periodicGridMap x=periodicGridMap y := by
  obtain ⟨⟨a,b⟩,x⟩ := x
  obtain ⟨⟨a',b'⟩,y⟩ := y
  have he := compatible_actual_collision _ periodicGrid_compatible (1/2) 1 (by norm_num) one_ne_zero
    (canonicalFaceLabel (1/2) 1 (by norm_num) one_ne_zero a b)
    (canonicalFaceLabel (1/2) 1 (by norm_num) one_ne_zero a' b') x y h
  simpa only [canonicalFaceValue,canonicalFaceLabel_gauge,periodicGridMap] using he

def referenceToPeriodicTorus : ReferenceSurface→PeriodicTorus :=
  Quotient.lift periodicGridMap periodicGridMap_respects_reference

theorem referenceToPeriodicTorus_cont : Continuous referenceToPeriodicTorus := periodicGridMap_cont.quotient_lift _

theorem referenceToPeriodicTorus_surj : Function.Surjective referenceToPeriodicTorus := by
  intro z
  obtain ⟨x,hx⟩ := periodicGridMap_surj z
  exact ⟨Quotient.mk _ x,hx⟩

def actualToPeriodicTorus (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    OnePoint (Scaled c s)→PeriodicTorus := referenceToPeriodicTorus ∘ (referenceSurfaceHomeo c s hc hs).symm

theorem actualToPeriodicTorus_cont (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Continuous (actualToPeriodicTorus c s hc hs) :=
  referenceToPeriodicTorus_cont.comp (referenceSurfaceHomeo c s hc hs).symm.continuous

theorem actualToPeriodicTorus_surj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) :
    Function.Surjective (actualToPeriodicTorus c s hc hs) :=
  referenceToPeriodicTorus_surj.comp (referenceSurfaceHomeo c s hc hs).symm.surjective

#print axioms periodicGridMap_surj
#print axioms actualToPeriodicTorus_cont
#print axioms actualToPeriodicTorus_surj
end ThomasYauInner
