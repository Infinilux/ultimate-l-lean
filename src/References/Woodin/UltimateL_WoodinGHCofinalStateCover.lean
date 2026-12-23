import UltimateL_WoodinGHOrdinalUnionBase
import UltimateL_WoodinGHThinCount

/-! Countably many labels cannot partition a cofinal supply of
hereditarily countable responses into non-cofinal classes. The response
class is given by an actual set-coded relation. All challenge selection,
unions, and countability assertions are internal to the structure. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_cofinal_hc_label {w H P L : M.Domain} (hw : M.IsOmega w) (dc : Dc_d J w)
    (space : ∀ z, M.mem z H ↔ Kh_counted_d w z) (small : M.CardinalLessOrEqual J P w)
    (trans : ∀ p C, M.PairMember J p C L → M.TransitiveSet C)
    (responses : ∀ a, M.mem a H → ∃ p C, M.mem p P ∧ M.PairMember J p C L ∧ M.mem a C) :
    ∃ p, M.mem p P ∧ ∀ a, M.mem a H → ∃ C, M.PairMember J p C L ∧ M.mem a C := by
  classical
  apply Classical.byContradiction
  intro no
  have block p (hp : M.mem p P) :
      ∃ a, M.mem a H ∧ ∀ C, M.PairMember J p C L → ¬M.mem a C := by
    apply Classical.byContradiction
    intro none
    apply no
    refine ⟨p,hp,fun a ah => ?_⟩
    apply Classical.byContradiction
    exact fun noC => none ⟨a,ah,fun C e ac => noC ⟨C,e,ac⟩⟩
  obtain ⟨f,inj⟩ := small
  obtainₛ X, cup := ⟪w ∪ H⟫
  letₛ T := ⟪n, V ∈ X | Formula.satisfies_isTransitive_iff(V) ∧
    ∀ p ∈ P, ⟨p,n⟩[_] ∈ f → ∃ a ∈ V, ∀ C, ⟨p,C⟩[_] ∈ L → a ∉ C⟫ using J with _tr, edge
  obtain ⟨G, gfn, sel⟩ := dc_uniformize_l Z hw dc (X:=H) (R:=T) (by
    intro n hn
    have nx := (cup n).mpr (.inl hn)
    by_cases ex : ∃ p, M.mem p P ∧ M.PairMember J p n f
    · obtain ⟨p,hp,pn⟩ := ex
      obtain ⟨a,ah,miss⟩ := block p hp
      obtain ⟨V,tv,sv,av,_⟩ := gh_hull_support Z hw ((space a).mp ah) ((space a).mp ah)
      have vh := (space V).mpr (gh_counted_subset Z hw tv sv fun _ h => h)
      refine ⟨V,vh,(edge n V).mpr ⟨nx,(cup V).mpr (.inr vh),tv,?_⟩⟩
      intro p' _ p'n
      obtain rfl := inj.2 p' p n p'n pn
      exact ⟨a,av,miss⟩
    · obtain ⟨e,empty⟩ := KP.exists_empty K
      have te : M.TransitiveSet e := fun t ht => (empty t ht).elim
      have se := ZF.exists_inclusionInjection Z J (show M.MemberSubset e w from fun t ht => (empty t ht).elim)
      have eh := (space e).mpr (gh_counted_subset Z hw te se fun _ h => h)
      exact ⟨e,eh,(edge n e).mpr ⟨nx,(cup e).mpr (.inr eh),te,fun p hp pn => (ex ⟨p,hp,pn⟩).elim⟩⟩)
  have gf := fn0_function_l K gfn
  obtainₛ D, read := ⟪a ∈ H | ∃ n ∈ w, ∃ V, ⟨n,V⟩[_] ∈ G ∧ a ∈ V⟫ using J
  have law a : M.mem a D ↔ ∃ n V, M.mem n w ∧ M.PairMember J n V G ∧ M.mem a V := by
    refine (read a).trans ⟨?_,?_⟩
    · rintro ⟨_,n,hn,V,nv,av⟩
      exact ⟨n,V,hn,nv,av⟩
    rintro ⟨n,V,hn,nv,av⟩
    have vh := (space V).mp (gf.output_mem_of_pairMember nv)
    exact ⟨(space a).mpr (gh_hc_trans V vh a av),n,hn,V,nv,av⟩
  have td : M.TransitiveSet D := by
    intro a ad b ba
    obtain ⟨n,V,hn,nv,av⟩ := (law a).mp ad
    exact (law b).mpr ⟨n,V,hn,nv,((edge n V).mp (sel n V nv)).2.2.1 a av b ba⟩
  obtainₛ idw, hid := ⟪idₛ(w)⟫ using J
  have sd := gh_dc_countable_indexed_union Z hw dc ⟨idw,hid.1⟩ gf.1
    (fun _ V _ nv => gh_thin_small Z hw ((space V).mp (gf.output_mem_of_pairMember nv))) law
  have dh := (space D).mpr (gh_counted_subset Z hw td sd fun _ h => h)
  obtain ⟨p,C,hp,pc,dC⟩ := responses D dh
  obtain ⟨n,hn,pn⟩ := inj.1.2.2 p hp
  obtain ⟨V,_,nv⟩ := gf.2.2 n hn
  obtain ⟨a,av,miss⟩ := ((edge n V).mp (sel n V nv)).2.2.2 p hp pn
  exact miss C pc (trans p C pc D dC a ((law a).mpr ⟨n,V,hn,nv,av⟩))

end UltimateL.Intro.RankMarker