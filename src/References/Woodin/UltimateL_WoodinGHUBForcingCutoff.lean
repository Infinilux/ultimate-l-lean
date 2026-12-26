import UltimateL_FMW
import UltimateL_SteelPoolCardinality
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! The forcing-size cutoff for the proper-class use of Steel's scale
argument. The class of bounded universal-Baire tests stabilizes on the
actual powerset of the reals. This avoids converting the *output* of
tree production back through homogeneous trees just to globalize its
Baireness. It asserts no tree production or source homogeneity. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1400000 in
set_predicate GhTreeUBAt / ghTreeUBAt_m (w A k) in M using Z, Z.1, J, K :=
  ⟪∀ P Q, cond_order_sat_l(P,Q,P) → Formula.satisfies_cardinalLessOrEqual_iff(P,k) →
    ∃ H Y F T S,
      KP.ord0_sat_l(H) ∧ Formula.satisfies_isCartesianProduct_iff(Y,w,H) ∧
      fseq_space_sat_l(w,Y,F) ∧ tree_sat_l(F,T) ∧ tree_sat_l(F,S) ∧
      (∀ x, fn0_sat_l(w,w,x) →
        (tp_projection_sat_l(w,w,Y,F,T,x) ↔ x ∈ A) ∧
        (tp_projection_sat_l(w,w,Y,F,S,x) ↔ x ∉ A)) ∧
      cr_force_cover_sat_l(P,Q,w,Y,F,T,S)⟫

theorem gh_treeUBAt_of_subset {w A k l : M.Domain} (sub : M.MemberSubset k l)
    (ub : GhTreeUBAt Z w A l) : GhTreeUBAt Z w A k :=
  fun P Q order small => ub P Q order
    (cardinal_le_trans (Z:=Z) small (cardinal_le_of_subset (Z:=Z) sub))

theorem gh_treeUB_iff_all_bounds {w A : M.Domain} (C : M.Models ZFC) :
    TreeUB Z w A ↔ ∀ k, M.IsOrdinal k → GhTreeUBAt Z w A k := by
  refine ⟨fun h _ _ P Q order _ => h P Q order,?_⟩
  intro all P Q order
  obtain ⟨κ,card,eq⟩ := ZFC.cardinal_rep_l J C P
  obtain ⟨f,bf⟩ := eq.symm Z J
  exact all κ card.1 P Q order ⟨f,bf.1⟩

set_option maxHeartbeats 2000000 in
set_predicate GhUBLeastFail / ghUBLeastFail_m (w A k) in M using Z, Z.1, J, K :=
  ⟪Formula.satisfies_isOrdinal_iff(k) ∧ ¬ GhTreeUBAt(w,A,k) ∧ ∀ j ∈ k, GhTreeUBAt(w,A,j)⟫

include Z in
private theorem gh_ub_least_failure {w A κ : M.Domain} (ord : M.IsOrdinal κ)
    (bad : ¬ GhTreeUBAt Z w A κ) :
    ∃ k, GhUBLeastFail Z w A k := by
  obtain ⟨a,sa⟩ := KP.exists_successor K κ
  have oa := KP.successor_isOrdinal K ord sa
  obtainₛ B,br := ⟪k ∈ a | ¬ GhTreeUBAt(w,A,k)⟫
  obtain ⟨k,kb,least⟩ := KP.mem_minimal_exists_d K ⟨κ,(br κ).mpr
    ⟨(sa κ).mpr (.inr fun _ => Iff.rfl),bad⟩⟩
  obtain ⟨ka,kbad⟩ := (br k).mp kb
  refine ⟨k,oa.mem ka,kbad,fun j jk => Classical.byContradiction fun jb => ?_⟩
  exact least j ((br j).mpr ⟨oa.transitive k ka j jk,jb⟩) jk

include Z in
private theorem gh_ub_least_failure_unique {w A k l : M.Domain}
    (a : GhUBLeastFail Z w A k) (b : GhUBLeastFail Z w A l) : k=l := by
  rcases KP.ordinal_trichotomy_l K a.1 b.1 with eq|lt|gt
  · exact eq
  · exact (a.2.1 (b.2.2 k lt)).elim
  · exact (b.2.1 (a.2.2 l gt)).elim

set_option maxHeartbeats 2500000 in
theorem gh_treeUB_stabilizes (C : M.Models ZFC) (w R : M.Domain) :
    ∃ γ, M.IsOrdinal γ ∧ ∀ A, M.MemberSubset A R →
      (GhTreeUBAt Z w A γ ↔ TreeUB Z w A) := by
  obtainₛ D,dr := ⟪A ∈ 𝒫(R) | ∃ k, Formula.satisfies_isOrdinal_iff(k) ∧ ¬ GhTreeUBAt(w,A,k)⟫
  obtainₛ L,lr,F,ff,read := ⟪A ∈ D ↦ k | GhUBLeastFail(w,A,k)⟫ using J
  case total =>
    intro A aD
    obtain ⟨_,k,ord,fail⟩ := (dr A).mp aD
    exact gh_ub_least_failure Z ord fail
  case unique =>
    intro A _ k l kmin lmin
    exact gh_ub_least_failure_unique Z kmin lmin
  have lo k (kl : M.mem k L) : M.IsOrdinal k := by
    obtain ⟨A,ak⟩ := (lr k).mp kl
    exact ak.2.1
  obtainₛ γ,gamma := ⟪⋃(L)⟫
  have ordγ : M.IsOrdinal γ := KP.ordinal_of_transitive_l K (fun k kg j jk => by
    obtain ⟨a,al,ka⟩ := (gamma k).mp kg
    exact (gamma j).mpr ⟨a,al,(lo a al).transitive k ka j jk⟩) (fun k kg => by
    obtain ⟨a,al,ka⟩ := (gamma k).mp kg
    exact (lo a al).mem ka)
  refine ⟨γ,ordγ,fun A sub => ⟨?_,fun h => (gh_treeUB_iff_all_bounds Z C).mp h γ ordγ⟩⟩
  intro γgood
  apply (gh_treeUB_iff_all_bounds Z C).mpr
  intro k ko
  apply Classical.byContradiction
  intro bad
  have aD := (dr A).mpr ⟨sub,k,ko,bad⟩
  obtain ⟨l,lL,al⟩ := ff.2.2 A aD
  have lγ : M.MemberSubset l γ := fun j jl => (gamma j).mpr ⟨l,lL,jl⟩
  exact ((read A l).mp al).2.2.1 (gh_treeUBAt_of_subset Z lγ γgood)

/-- The cutoff may be taken Woodin. Any proof of bounded absolute
complementarity on forcing notions of at most that size (or more)
already establishes unrestricted universal Baireness. -/
theorem gh_universal_baire_woodin_cutoff (C : M.Models ZFC) {w R : M.Domain}
    (real : Baire_d J w R) (pc : Wd_proper_d J) :
    ∃ δ, Woodin_d J δ ∧ ∀ A, M.MemberSubset A R →
      (GhTreeUBAt Z w A δ ↔ UniversalBaire (M:=M) w R A) := by
  obtain ⟨γ,og,read⟩ := gh_treeUB_stabilizes Z C w R
  obtain ⟨δ,gd,wd⟩ := pc γ og
  have od : M.IsOrdinal δ := by
    obtain ⟨_,_,_,_,reg,_,_,_⟩ := wd
    exact reg.isCardinal.1
  refine ⟨δ,wd,fun A sub => ⟨?_,?_⟩⟩
  · intro h
    have t := (read A sub).mp (gh_treeUBAt_of_subset Z (od.transitive.memberSubset gd) h)
    exact (UltimateL.Sealing.theorem32 C real sub).mpr t
  · intro h
    exact (gh_treeUB_iff_all_bounds Z C).mp ((UltimateL.Sealing.theorem32 C real sub).mp h) δ od

#print axioms gh_treeUBAt_of_subset
#print axioms gh_treeUB_iff_all_bounds
#print axioms gh_treeUB_stabilizes
#print axioms gh_universal_baire_woodin_cutoff
end UltimateL.Intro.RankMarker
