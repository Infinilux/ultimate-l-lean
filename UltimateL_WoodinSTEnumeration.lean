import UltimateL_WoodinSTRelativeTest
import UltimateL_WoodinSTSmallCardinalSyntax

/-! The range of a local enumeration must be the actual second
uncountable ordinal of L[S,x].  In the ambient model this ordinal is
countable.  The graph chosen for one x is in H, and so has a real
name in the very same quotient. No choice over all real x yet. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


set_predicate GhSTOnto / ghSTOnto_m (w c e) in M using Z.1 :=
  ⟪fn0_sat_l(w,c,e) ∧ ∀ a ∈ c, ∃ i ∈ w, rd_entry0_sat_l(i,a,e)⟫

theorem gh_st_onto_delta {n} (w c e : Term n) : (ghSTOnto_m w c e).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))

set_predicate GhSTEnumeration / ghSTEnumeration_m (H S w x e) in M using Z :=
  ⟪e ∈ H ∧ ∃ T ∈ H, GhSTInsideSeed(H,S,x,T) ∧
    ∃ c ∈ H, GhSTSmallTwo(H,T,w,c) ∧ GhSTOnto(w,c,e)⟫

theorem gh_st_enumeration_delta {n} (H S w x e : Term n) :
    (ghSTEnumeration_m H S w x e).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.conj (gh_st_inside_seed_delta ..)
    (.existsMem _ (.conj (gh_st_small_two_delta ..) (gh_st_onto_delta ..)))))

variable {w R η H S ξ x d c e : M.Domain}
   (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
   (card : M.IsCardinal J η) (we : M.mem w η)
   (hh : H_d J η H) (xe : M.mem ξ η) (sub : M.MemberSubset S ξ)
   (xr : M.mem x R) (dx : GhSDegree S R x d)
   (value : GhLarsonDegreeValue ghLarsonOmegaTwoSchema ⟨fun _ => w,fun _ => w⟩ S R d c)

theorem gh_st_enumerate_countable (cw : M.CardinalLessOrEqual J c w) (wc : M.mem w c) :
    ∃ f, GhSTOnto (M:=M) w c f := by
  obtain ⟨u,fn,inj⟩ := cw
  obtainₛ (point) f,ff,read := ⟪i ∈ w ↦ a ∈ c |
    rd_entry0_sat_l(a,i,u) ∨ ((¬ ∃ b ∈ c, rd_entry0_sat_l(b,i,u)) ∧
      GhEqual(a,w))⟫ using J
  case value =>
    intro i _
    by_cases h : ∃ b, M.mem b c ∧ Rd_entry_d b i u
    · obtain ⟨b,bc,bi⟩ := h
      exact ⟨b,bc,.inl bi,fun y g =>
        inj _ _ _ bi (g.resolve_right fun l => l.1 ⟨b,bc,bi⟩)⟩
    exact ⟨w,wc,.inr ⟨h,rfl⟩,fun y g =>
      Eq.symm (g.resolve_left fun l => h ⟨y,fn.input_mem_of_pairMember l,l⟩).2⟩
  refine ⟨f,fn0_of_function_l K ff,?_⟩
  intro a ac
  obtain ⟨i,iw,ai⟩ := fn.2.2 _ ac
  exact ⟨i,iw,(read i a).mpr ⟨iw,.inl ai⟩⟩

include real ad dc card we hh xe sub xr dx value in
theorem gh_st_enumeration_iff :
    GhSTEnumeration (M:=M) H S w x e ↔ GhSTOnto (M:=M) w c e := by
  have fx := (real.2 _).mp xr
  constructor
  · rintro ⟨_,T,_,inside,c',_,two,onto⟩
    have seed := (gh_st_inside_seed Z real.1 card we hh xe sub fx).mp inside
    have eq := gh_st_inner_two_unique Z ((gh_st_small_two_iff Z).mp two)
      (gh_st_hereditary_omega_two_of_degree Z real ad dc card we hh xe sub xr dx seed value)
    exact eq ▸ onto
  intro onto
  obtain ⟨T,seed⟩ := seed_exists Z S x
  have inside := (gh_st_inside_seed Z real.1 card we hh xe sub fx).mpr seed
  have two := gh_st_hereditary_omega_two_of_degree Z real ad dc card we hh xe sub xr dx seed value
  obtain ⟨oc,size,_⟩ := gh_larson_omega_two_degree_countable Z real ad dc
    (card.1.mem xe) sub xr dx seed value
  have ce := gh_st_countable_below Z card we oc size
  have eh := gh_st_hereditary_graph Z real.1 card we hh we ce (fn0_function_l K onto.1)
  exact ⟨eh,T,inside.1,inside,c,ZF.h_ordinal_l J Z (gh_st_hereditary_limit Z real.1 card we) hh ce,
    (gh_st_small_two_iff Z).mpr two,onto⟩

include real ad dc card we hh xe sub xr dx value in
theorem gh_st_enumeration_exists :
    ∃ e, GhSTEnumeration (M:=M) H S w x e := by
  obtain ⟨T,seed⟩ := seed_exists Z S x
  obtain ⟨_,size,wc⟩ := gh_larson_omega_two_degree_countable Z real ad dc
    (card.1.mem xe) sub xr dx seed value
  obtain ⟨e,onto⟩ := gh_st_enumerate_countable Z size wc
  exact ⟨e,(gh_st_enumeration_iff Z real ad dc card we hh xe sub xr dx value).mpr onto⟩

#print axioms gh_st_enumeration_delta
#print axioms gh_st_enumerate_countable
#print axioms gh_st_enumeration_iff
#print axioms gh_st_enumeration_exists
end UltimateL.Intro.RankMarker
