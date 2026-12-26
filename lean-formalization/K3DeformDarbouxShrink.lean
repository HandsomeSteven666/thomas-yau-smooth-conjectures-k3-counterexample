import K3DeformBaseBump
noncomputable section
open scoped ContDiff Topology
open Set Filter Metric Topology ThomasYauCuspChart ThomasYauAtlas
namespace ThomasYauDeform

def farBase : Set P := {x | (1/2:ℝ)<‖cuspT x‖}
theorem farBase_open : IsOpen (cuspPlaneOpen∩farBase) := by
  have hc : ContinuousOn cuspT cuspPlaneOpen :=
    ((show ContinuousOn graphAmbient cuspPlaneOpen from graph_smooth.continuousOn.mono (fun _ h=>h.1)).fst)
  exact hc.isOpen_inter_preimage cuspPlaneOpen_open (isOpen_lt continuous_const continuous_norm)

theorem farBase_zero : (0:P)∈farBase := by
  change (1/2:ℝ)<‖cuspT (0:P)‖
  simp [cuspT,Complex.one_cpow]
  norm_num

theorem actual_darboux_away_base_bump (k : ℂ) (hk : k≠0) :
    ∃ (q : ℂ→ℂ) (e : PartialHomeomorph P P),
      0∈e.source ∧ 0∈e.target ∧ (e:P→P)=weightedMap q ∧
      e.source⊆cuspPlaneOpen ∧ e.source⊆farBase ∧
      ContDiffOn ℂ ∞ e e.source ∧ ContDiffOn ℂ ∞ e.symm e.target ∧
      ∀ p∈e.source, HasFDerivAt (weightedMap q) (weightedMapD q p) p ∧
        (cuspDefect (e p)=0 ↔ cuspDefect p=0) ∧
        ∀ u v : P, wedge (weightedMapD q p u) (weightedMapD q p v)=residueCoeff k p*wedge u v := by
  obtain ⟨q,e,h0,h0',hm,he,hs,ht,hd⟩ := actual_darboux_smooth_homeo k hk
  let E' := e.restrOpen (cuspPlaneOpen∩farBase) farBase_open
  have hS : E'.source=e.source∩(cuspPlaneOpen∩farBase) := rfl
  have h0S : (0:P)∈E'.source := ⟨h0,cuspPlaneOpen_zero,farBase_zero⟩
  have h0T : (0:P)∈E'.target := by
    have h := E'.map_source h0S
    change e 0∈E'.target at h
    rwa [hm,weightedMap_zero] at h
  have hT : E'.target⊆e.target := fun _ h=>h.1
  exact ⟨q,E',h0S,h0T,hm,fun _ h=>h.2.1,fun _ h=>h.2.2,
    hs.mono (fun _ h=>h.1),ht.mono hT,fun p hp=>hd p hp.1⟩

#print axioms actual_darboux_away_base_bump
end ThomasYauDeform
