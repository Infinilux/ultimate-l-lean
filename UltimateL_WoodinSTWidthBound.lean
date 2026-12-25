import UltimateL_WoodinSTLargestAlphabet
import UltimateL_WoodinSTUnselectable
import UltimateL_WoodinGHDiagonalBound
import UltimateL_WoodinGHTreeUniform

/-! A uniform *strict* bound below Θ on every least Suslin alphabet
in the actual generated universe. No AD_R equivalence, largest
Suslin cardinal hypothesis or Σ₁ reflection is used. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ κ A S E B C : M.Domain}

/-- The paired diagonal relation cannot be Suslin: uniformization
from any one of its trees would choose a non-OD(A,p) real at p. -/
theorem gh_st_unary_obstruction (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (whole : ∀ y, La_d S y) :
    ∃ E, M.MemberSubset E R ∧ ∀ p, M.IsOrdinal p → ¬ GhOrdinaryProjection Z w p E := by
  obtain ⟨C,_,_,_,total,miss⟩ := gh_st_avoid_relation Z real ad dc ar seed whole
  obtainₛ E,read := ⟪t ∈ R | ∃ x ∈ R, ∃ y ∈ R, GhSplit(w,t,x,y) ∧ rd_entry0_sat_l(x,y,C)⟫ using J
  refine ⟨E,fun t h => ((read t).mp h).1,?_⟩
  rintro p op ⟨Q,H,T,pair,space,_,proj⟩
  apply miss
  refine gh_tree_uniformize Z (T:=T) real op pair space ?_ total
  intro t tr x xr y yr split
  refine (proj t (fn0_of_function_l K ((real.2 t).mp tr))).trans ⟨?_,?_⟩
  · intro hit
    obtain ⟨_,a,_,b,_,ab,yes⟩ := (read t).mp hit
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 split ab
    exact yes
  exact fun h => (read t).mpr ⟨tr,x,xr,y,yr,split,h⟩

set_predicate GhSTSuslin / ghSTSuslin_m (w R Y) in M using Z, Z.1, K, J :=
  ⟪Y ⊆ R ∧ ∃ p, Formula.satisfies_isOrdinal_iff(p) ∧ GhParameterProjection(w,p,Y)⟫

set_predicate GhSTWidth / ghSTWidth_m (w R κ) in M using Z, Z.1, K, J :=
  ⟪Formula.satisfies_isOrdinal_iff(κ) ∧ ∃ Y, Y ⊆ R ∧ GhParameterProjection(w,κ,Y) ∧
    ∀ i ∈ κ, ¬ GhParameterProjection(w,i,Y)⟫

/-- The entire internal Suslin pointclass is covered by real codes.
In fact every Suslin Y continuously reduces to the complement of
any nonsuslin E. The reduction is positive even when Y isn't SCS. -/
theorem gh_st_suslin_cover (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (er : M.MemberSubset E R) (miss : ∀ p, M.IsOrdinal p → ¬ GhOrdinaryProjection Z w p E) :
    ∃ C, (∀ Y, M.mem Y C ↔ GhSTSuslin Z w R Y) ∧ GhPoolCover Z R C := by
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ C,mem := ⟪Y ∈ P | GhSTSuslin(w,R,Y)⟫ using J
  obtain ⟨D,cm⟩ := cm_exists_l K R E
  have dr : M.MemberSubset D R := fun y h => ((cm y).mp h).1
  have rev : ∀ y, M.mem y E ↔ M.mem y R ∧ ¬ M.mem y D := by
    intro y
    refine ⟨fun ye => ⟨er y ye,fun yd => ((cm y).mp yd).2 ye⟩,?_⟩
    exact fun h => Classical.byContradiction fun no => h.2 ((cm y).mpr ⟨h.1,no⟩)
  obtain ⟨b,basis⟩ := basis_exists Z real
  let u := b.w
  let I := b.T
  let U := b.U
  let V := b.V
  let L := b.E
  let d := b.d
  obtainₛ W,union := ⟪R ∪ C⟫
  obtainₛ G,rel,read := ⟪r,Y ∈ W | r ∈ R ∧ Y ∈ C ∧ GhReadCone(u,R,I,U,V,L,d,D,r,Y)⟫ using J
  refine ⟨C,fun Y => ⟨fun h => ((mem Y).mp h).2,fun h => (mem Y).mpr ⟨(pow Y).mpr h.1,h⟩⟩,
    G,⟨rel.1,fun r Y B ry rb =>
      gh_read_cone_unique Z basis ((read r Y).mp ry).2.2.2.2 ((read r B).mp rb).2.2.2.2⟩,?_⟩
  intro Y yc
  obtain ⟨yr,p,op,tree⟩ := ((mem Y).mp yc).2
  have red : Reduces (M:=M) w R Y D := by
    refine (unary_wadge_semilinearity_of_ad Z real ad D Y E dr yr rev).resolve_right ?_
    intro wrong
    obtain ⟨q,qt,bad⟩ := gh_suslin_of_reduces Z real th er wrong op tree
    exact miss q (th.1.mem qt) bad
  have signed : GhSignedReducible Z R b.T Y D := by
    apply (gh_signed_iff_either_reduces Z basis.reals basis.finite yr).mpr
    rw [basis.reals.1.eq_l Z.1 real.1]
    exact .inl red
  obtain ⟨r,rr,hit⟩ := gh_read_cone Z basis signed
  exact ⟨r,rr,(read r Y).mpr ⟨(union r).mpr (.inl rr),(union Y).mpr (.inr yc),rr,yc,hit⟩⟩

/-- Bound the true widths below Θ without choosing trees for a family:
the internal rank selection only needs the ordinals of possible trees. -/
theorem gh_st_width_bound (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S) (whole : ∀ y, La_d S y)
    (th : Theta J R θ) : ∃ η, M.mem η θ ∧ ∀ κ, GhSTWidth Z w R κ → M.mem κ η := by
  obtain ⟨E,er,no⟩ := gh_st_unary_obstruction Z real ad dc ar seed whole
  obtain ⟨D,catalog,cover⟩ := gh_st_suslin_cover Z real ad th er no
  obtainₛ V,un := ⟪D ∪ θ⟫
  obtainₛ W,_rel,law := ⟪Y,p ∈ V | GhParameterProjection(w,p,Y)⟫ using J
  have total Y (yc : M.mem Y D) : ∃ p, M.mem p θ ∧ Rd_entry_d Y p W := by
    obtain ⟨_,q,oq,tree⟩ := (catalog Y).mp yc
    obtain ⟨p,pt,t⟩ := gh_small_suslin_projection Z real th oq tree
    exact ⟨p,pt,(law _ _).mpr ⟨(un _).mpr (.inl yc),(un _).mpr (.inr pt),t⟩⟩
  obtain ⟨η,et,bd⟩ := gh_cover_rank_bound Z real ar seed whole th cover total
  refine ⟨η,et,?_⟩
  rintro κ ⟨ok,Y,yr,t,min⟩
  obtain ⟨p,pe,yp⟩ := bd Y ((catalog Y).mpr ⟨yr,κ,ok,t⟩)
  rcases KP.ordinal_trichotomy_l K ok ((th.1.mem et).mem pe) with eq|lt|gt
  · exact eq.symm ▸ pe
  · exact (th.1.mem et).transitive p pe κ lt
  exact (min p gt ((law Y p).mp yp).2.2).elim

#print axioms gh_st_unary_obstruction
#print axioms gh_st_suslin_cover
#print axioms gh_st_width_bound
end UltimateL.Intro.RankMarker
