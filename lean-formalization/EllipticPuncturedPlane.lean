import EllipticFundamentalCycle
import EllipticLocalSurface
import Mathlib.Analysis.NormedSpace.Connected
import Mathlib.Data.Complex.Module
open scoped Topology
open Set Metric Topology
open ThomasYauProjection ThomasYauClosedPaths ThomasYauPrimitive
noncomputable section
namespace ThomasYauInner

theorem complex_punctured_ball_connected (z : ℂ) (r : ℝ) (hr : 0<r) :
    IsConnected (ball z r \ {z}) := by
  let f : ℝ × ℂ → ℂ := fun p => z+p.1 • p.2
  have hf : Continuous f := continuous_const.add (continuous_fst.smul continuous_snd)
  have hI : IsPathConnected (Ioo (0:ℝ) r) := (convex_Ioo 0 r).isPathConnected (nonempty_Ioo.mpr hr)
  have hs : IsPathConnected (sphere (0:ℂ) 1) :=
    isPathConnected_sphere (by rw [← Complex.basisOneI.mk_eq_rank'']; simp) 0 zero_le_one
  have hi := (hI.isConnected.prod hs.isConnected).image f hf.continuousOn
  have he : f '' (Ioo 0 r ×ˢ sphere (0:ℂ) 1)=ball z r \ {z} := by
    ext w
    constructor
    · rintro ⟨⟨t,u⟩,⟨ht,hu⟩,rfl⟩
      have hnorm : ‖u‖=1 := by simpa [mem_sphere,dist_zero_right] using hu
      change z+t • u∈ball z r \ {z}
      rw [mem_diff,mem_ball,dist_eq_norm,add_sub_cancel_left]
      refine ⟨?_,?_⟩
      · rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hnorm,mul_one]
        exact ht.2
      · intro he
        have hh : z+t • u=z := he
        have hn : ‖t • u‖=0 := by rw [add_eq_left.mp hh,norm_zero]
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1,hnorm,mul_one] at hn
        exact ht.1.ne' hn
    · rintro ⟨hw,hn⟩
      let d := ‖w-z‖
      have hd : 0<d := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      let u : ℂ := d⁻¹ • (w-z)
      have hu : u∈sphere (0:ℂ) 1 := by
        rw [mem_sphere,dist_zero_right]
        change ‖d⁻¹ • (w-z)‖=1
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hd),inv_mul_cancel₀ hd.ne']
      refine ⟨(d,u),⟨⟨hd,by simpa [d,mem_ball,dist_eq_norm] using hw⟩,hu⟩,?_⟩
      change z+d • (d⁻¹ • (w-z))=w
      rw [smul_smul,mul_inv_cancel₀ hd.ne',one_smul]; abel
  rw [he] at hi
  exact hi

/-- The surface has a connected punctured chart at each of its actual branch
    vertices, small enough to contain no other vertex. -/
theorem actual_vertex_punctured_neighbourhood_in (c s : ℝ) (hc : c∈Ioo (0:ℝ) 1) (hs : s≠0)
    (v : OnePoint (Scaled c s)) (hv : v∈actualVertices c s)
    (W : Set (OnePoint (Scaled c s))) (hW : IsOpen W) (hvW : v∈W) :
    ∃ N : Set (OnePoint (Scaled c s)), IsOpen N ∧ v∈N ∧
      N ∩ actualVertices c s={v} ∧ IsConnected (N \ {v}) ∧ N⊆W := by
  haveI : LocallyCompactSpace (Scaled c s) := scaled_locallyCompact c s
  have hf : (actualVertices c s).Finite :=
    finite_of_ncard_ne_zero (by rw [actualVertices_four c s hs]; decide)
  obtain ⟨U,hU,f,hfemb,x,hfx⟩ := compactElliptic_local_plane c s hc hs v
  let V := f ⁻¹' ((actualVertices c s \ {v})ᶜ ∩ W)
  have hV : IsOpen V := ((hf.diff (t:={v})).isClosed.isOpen_compl.inter hW).preimage hfemb.continuous
  have hx : x∈V := by
    change f x∈(actualVertices c s \ {v})ᶜ ∩ W
    rw [hfx]; exact ⟨by simp,hvW⟩
  have hV' : IsOpen ((Subtype.val : U→ℂ) '' V) := hU.isOpenEmbedding_subtypeVal.isOpenMap _ hV
  obtain ⟨r,hr,hsub⟩ := Metric.isOpen_iff.mp hV' x.val ⟨x,hx,rfl⟩
  let B := (Subtype.val : U→ℂ) ⁻¹' ball x.val r
  have hB : IsOpen B := isOpen_ball.preimage continuous_subtype_val
  let N := f '' B
  have hN : IsOpen N := hfemb.isOpenMap _ hB
  have hxB : x∈B := by change x.val∈ball x.val r; exact mem_ball_self hr
  have hNmem : v∈N := ⟨x,hxB,hfx⟩
  have hBV : B⊆V := by
    intro y hy
    obtain ⟨u,hu,he⟩ := hsub hy
    exact (Subtype.ext he : u=y) ▸ hu
  have hi : N ∩ actualVertices c s={v} := by
    ext p
    constructor
    · rintro ⟨⟨y,hy,rfl⟩,hp⟩
      have hh := (hBV hy).1
      change f y∉actualVertices c s \ {v} at hh
      by_cases he : f y=v
      · exact he
      · exact False.elim (hh ⟨hp,he⟩)
    · rintro rfl
      exact ⟨hNmem,hv⟩
  have hBconn : IsConnected (B \ {x}) := by
    have he : (Subtype.val : U→ℂ) '' (B \ {x})=ball x.val r \ {x.val} := by
      ext p
      constructor
      · rintro ⟨y,⟨hy,hn⟩,rfl⟩
        exact ⟨hy,fun h => hn (Subtype.ext h)⟩
      · rintro ⟨hp,hn⟩
        obtain ⟨y,hy,rfl⟩ := hsub hp
        exact ⟨y,⟨hp,fun he => hn (congrArg Subtype.val he)⟩,rfl⟩
    have hh : IsConnected ((Subtype.val : U→ℂ) '' (B \ {x})) := he.symm ▸ complex_punctured_ball_connected x.val r hr
    exact ⟨hh.1.of_image,IsInducing.subtypeVal.isPreconnected_image.mp hh.2⟩
  have hNconn : IsConnected (N \ {v}) := by
    have he : f '' (B \ {x})=N \ {v} := by
      ext p
      constructor
      · rintro ⟨y,⟨hy,hn⟩,rfl⟩
        exact ⟨⟨y,hy,rfl⟩,fun h => hn (hfemb.injective (h.trans hfx.symm))⟩
      · rintro ⟨⟨y,hy,rfl⟩,hn⟩
        exact ⟨y,⟨hy,fun he => hn (he ▸ hfx)⟩,rfl⟩
    rw [← he]
    exact hBconn.image f hfemb.continuous.continuousOn
  exact ⟨N,hN,hNmem,hi,hNconn,by rintro z ⟨y,hy,rfl⟩; exact (hBV hy).2⟩

#print axioms complex_punctured_ball_connected
#print axioms actual_vertex_punctured_neighbourhood_in
end ThomasYauInner
