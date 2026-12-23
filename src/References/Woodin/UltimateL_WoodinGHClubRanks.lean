import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank
import UltimateL_WoodinGHClubJensen

/-! The real seed and the successors of bounded inputs fit in any sufficiently
high limit rank. This is a rank estimate in ZF and uses no well-order of the reals. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable {A R V d : M.Domain}

set_predicate GhClubShelf / ghClubShelf_m (S i d) in M using Z, J :=
  ⟪∃ Y V, Relative.ja_value_sat_l(S,i,Y) ∧ v_sat_l(d,V) ∧ Y ∈ V⟫

set_predicate GhClubLow / ghClubLow_m (S κ i) in M using Z, J :=
  ⟪∃ d ∈ κ, GhClubShelf(S,i,d)⟫

include Z in
theorem gh_club_seed_rank (real : Baire_d J w R) (ar : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (lim : M.IsLimitOrdinal d) (wd : M.mem w d)
    (rank : V_d J d V) : M.MemberSubset S V := by
  have wV := ZF.v_ordinal_mem_l J Z rank wd
  have rV : M.mem R V := by
    apply v_relations_mem_l J rank lim wV
    intro f fr
    exact (fn0_of_function_l K ((real.2 f).mp fr)).1
  obtain ⟨p,pair,_,_,min⟩ := seed
  obtain ⟨Q,qV,hQ⟩ := (rd_v_limit_closed_l Z lim rank).exists_l K .pair
    (v_subset_mem_l J rank rV ar) rV rV
  have eq := Z.1.eq_of_same_members Q p fun x => (hQ x).trans (pair x).symm
  exact min V (v_transitive_l J rank) (eq ▸ qV)

include Z in
theorem gh_club_step_rank (lim : M.IsLimitOrdinal d) (rank : V_d J d V)
    (xv : M.mem X V) (step : Jh_step_d X Y) : M.MemberSubset Y V := by
  obtain ⟨U,ins,close⟩ := step
  apply (rd_closure_spec_l P₀ close).2.2 V (rd_v_limit_closed_l Z lim rank)
  intro t ht
  rcases (ins t).mp ht with h|h
  · exact v_transitive_l J rank X xv t h
  · exact (Z.1.eq_of_same_members t X h).symm ▸ xv

#print axioms gh_club_seed_rank
#print axioms gh_club_step_rank
end UltimateL.Intro.RankMarker
