import EllipticOpenEdges
open scoped Topology
open Set Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

abbrev EdgeLabel := Bool × Fin 3 × Bool
def outerEdgeLeft (k : Fin 3) : Fin 3 := if k=0 then 1 else 0
def outerEdgeRight (k : Fin 3) : Fin 3 := if k=2 then 1 else 2
theorem outerEdgeLeft_ne_right (k : Fin 3) : outerEdgeLeft k≠outerEdgeRight k := by fin_cases k <;> decide
theorem outerEdgeLeft_ne (k : Fin 3) : outerEdgeLeft k≠k := by fin_cases k <;> decide
theorem outerEdgeRight_ne (k : Fin 3) : outerEdgeRight k≠k := by fin_cases k <;> decide

def liftedEdgePoint (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) (t : unitInterval) :
    OnePoint (Scaled c s) :=
  if e.1 then
    exteriorLift c s (outerEdgeLeft e.2.1) e.2.2
      ⟨outerEdgePoint c s hc.1 hs e.2.1 t,(outerEdgePoint_mem c s hc.1 hs _ _ _
        (outerEdgeLeft_ne_right _) (outerEdgeLeft_ne _) (outerEdgeRight_ne _) t).1⟩
  else innerLift c s e.2.2 (innerEdgeInput c s hc.1 hs e.2.1 t)

def baseEdgePoint (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) (t : unitInterval) :
    OnePoint ℂ := if e.1 then outerEdgePoint c s hc.1 hs e.2.1 t else innerEdgePoint c s e.2.1 t

theorem liftedEdgePoint_proj (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) (t : unitInterval) :
    compactEllipticProjection c s (liftedEdgePoint c s hc hs e t)=baseEdgePoint c s hc hs e t := by
  obtain ⟨a,k,b⟩ := e
  cases a <;> simp [liftedEdgePoint,baseEdgePoint,innerLift_projection,exteriorLift_projection,innerEdgeInput,innerEdgePoint]

theorem liftedEdgePoint_cont (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    Continuous (liftedEdgePoint c s hc hs e) := by
  obtain ⟨a,k,b⟩ := e
  cases a
  · exact OnePoint.continuous_coe.comp ((triangleSheet_cont c s hc.1 b).comp
      (((actualBaryHomeo c s hc.1 hs).continuous.comp
      (continuous_subtype_val.comp (innerEdgeHomeo k).continuous)).subtype_mk _))
  · exact (exteriorLift_cont c s hc hs (outerEdgeLeft k) b).comp
      ((outerEdgePoint_cont c s hc.1 hs k).subtype_mk _)

theorem liftedEdgePoint_regular (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel)
    (t : unitInterval) (ht : t∈unitOpen) :
    liftedEdgePoint c s hc hs e t ∉ actualVertices c s := by
  change compactEllipticProjection c s (liftedEdgePoint c s hc hs e t) ∉ compactBranchSet c s
  rw [liftedEdgePoint_proj]
  obtain ⟨a,k,b⟩ := e
  cases a
  · exact innerEdgePoint_regular c s hc.1 hs k ht
  · exact outerEdgePoint_regular c s hc.1 hs k ht

theorem liftedEdgePoint_open_unique (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (e f : EdgeLabel) (t u : unitInterval) (ht : t∈unitOpen) (hu : u∈unitOpen)
    (h : liftedEdgePoint c s hc hs e t=liftedEdgePoint c s hc hs f u) : e=f ∧ t=u := by
  have hp := congrArg (compactEllipticProjection c s) h
  rw [liftedEdgePoint_proj,liftedEdgePoint_proj] at hp
  obtain ⟨a,i,b⟩ := e
  obtain ⟨d,j,q⟩ := f
  cases a <;> cases d
  · change innerEdgePoint c s i t=innerEdgePoint c s j u at hp
    have he := inner_open_edge_unique c s hc.1 hs i j t u ht hu hp
    subst j
    have htu := innerEdgePoint_injective c s hc.1 hs i hp
    subst u
    have hb := innerLift_separated c s (innerEdgeInput c s hc.1 hs i t)
        (innerEdgeParam_branch_free c s hc.1 hs i t ht) b q h
    subst q
    exact ⟨rfl,rfl⟩
  · exact False.elim (inner_outer_open_edge_disjoint c s hc.1 hs i j t u hu hp)
  · exact False.elim (inner_outer_open_edge_disjoint c s hc.1 hs j i u t ht hp.symm)
  · change outerEdgePoint c s hc.1 hs i t=outerEdgePoint c s hc.1 hs j u at hp
    have he := outer_open_edge_unique c s hc.1 hs i j t u ht hu hp
    subst j
    have htu := outerEdgePoint_injective c s hc.1 hs i hp
    subst u
    have hb := exteriorLift_separated c s (outerEdgeLeft i)
      ⟨outerEdgePoint c s hc.1 hs i t,(outerEdgePoint_mem c s hc.1 hs _ _ _
        (outerEdgeLeft_ne_right _) (outerEdgeLeft_ne _) (outerEdgeRight_ne _) t).1⟩
      (outerEdgePoint_regular c s hc.1 hs i ht) b q h
    subst q
    exact ⟨rfl,rfl⟩

def openEdgeCell (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    Set (OnePoint (Scaled c s)) :=
  liftedEdgePoint c s hc hs e '' unitOpen

theorem actual_open_edges_disjoint (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (e f : EdgeLabel) (he : e≠f) : Disjoint (openEdgeCell c s hc hs e) (openEdgeCell c s hc hs f) := by
  rw [Set.disjoint_left]
  rintro z ⟨t,ht,rfl⟩ ⟨u,hu,h⟩
  exact he (liftedEdgePoint_open_unique c s hc hs e f t u ht hu h.symm).1

theorem actual_open_edges_nonempty (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    (openEdgeCell c s hc hs e).Nonempty :=
  ⟨_,edgeMidpoint,edgeMidpoint_open,rfl⟩

theorem actual_open_edge_closure (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    closure (openEdgeCell c s hc hs e) = range (liftedEdgePoint c s hc hs e) := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  have hcont := liftedEdgePoint_cont c s hc hs e
  apply subset_antisymm
  · exact closure_minimal (fun _ ⟨t,_,h⟩ => ⟨t,h⟩) (isCompact_range hcont).isClosed
  · have h := image_closure_subset_closure_image (s:=unitOpen) hcont
    rw [unitOpen_dense,image_univ] at h
    exact h

theorem actual_open_edge_avoids_vertices (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0) (e : EdgeLabel) :
    Disjoint (openEdgeCell c s hc hs e) (actualVertices c s) := by
  rw [Set.disjoint_left]
  rintro z ⟨t,ht,rfl⟩ hz
  exact liftedEdgePoint_regular c s hc hs e t ht hz

theorem twelve_edge_labels : Fintype.card EdgeLabel = 12 := by decide

#print axioms actual_open_edges_disjoint
#print axioms actual_open_edges_nonempty
#print axioms actual_open_edge_closure
#print axioms actual_open_edge_avoids_vertices
#print axioms twelve_edge_labels
end ThomasYauInner
