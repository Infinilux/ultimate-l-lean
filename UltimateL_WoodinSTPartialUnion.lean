import UltimateL_WoodinSTTotalRank
import UltimateL_WoodinGHUnionNormCut
import UltimateL_WoodinGHUnionMartin

/-! A partial rank with presented comparison inhabits the SCS union:
recover the domain as two sections, provide an actual zero-rank real,
and totalize the rank by finite Boolean operations on its comparison.
Ordinal membership uses the represented quotient, never absoluteness
of externally assigned ranks. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ ζ D F E f g U : M.Domain}

set_option maxHeartbeats 3600000 in
theorem gh_st_partial_to_union (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (un : GhSCSUniverse Z w R f g U) (ord : M.IsOrdinal ζ) (wζ : M.mem w ζ)
    (part : GhSTPartialNorm Z w R D ζ F E) (presented : GhPresented Z w R θ E) :
    M.mem D U ∧ (∃ a z, M.mem a D ∧ M.mem a U ∧ Rd_entry_d a z F ∧
      (∀ i, ¬ M.mem i z) ∧ M.mem z U) ∧ M.mem ζ U := by
  obtain ⟨z,hz,zw⟩ := real.1.1.1
  obtain ⟨o,so,ow⟩ := real.1.1.2 z zw
  have lo := ord.transitive _ wζ _ zw
  have hi := ord.transitive _ wζ _ ow
  obtain ⟨a,da,az⟩ := part.2.2.1 z lo
  obtain ⟨b,db,bo⟩ := part.2.2.1 o hi
  obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
  have rr {t} (tf : Fn0_d w w t) := (real.2 t).mpr (fn0_function_l K tf)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) ζ F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨E,presented,fun t tf => part.2.2.2 t (rr tf) _ (rr (co.2.1.2.2 t tf))
      _ (rr (co.1.2.2 t tf)) (spl t tf)⟩
  have sa := gh_pc_pin_real Z real ad dc th co (part.1 _ da)
    (fun x y => GhRankLt (M:=M) ζ F y x) (cmp co.2.1 co.1)
  have sb := gh_pc_pin_real Z real ad dc th co (part.1 _ db)
    (fun x y => GhRankLt (M:=M) ζ F x y) (cmp co.1 co.2.1)
  have du : M.mem D U := by
    obtain ⟨D',pres,read⟩ := gh_pc_or Z real ad dc th sa sb
    have dr := (gh_two_suslin_of_presented Z real ad dc th pres).1
    have eq : D'=D := by
      apply Z.1.eq_of_same_members
      intro x
      by_cases xr : M.mem x R
      · exact (read x (fn0_of_function_l K ((real.2 x).mp xr))).trans
          (gh_st_rank_domain Z ord hz lo so.predecessor_mem hi part.2.1 az bo x).symm
      exact iff_of_false (fun h => xr (dr _ h)) (fun h => xr (part.1 _ h))
    exact (gh_union_presented_iff Z real idx ad dc th un part.1).mpr (eq ▸ pres)
  have tr := gh_parameter_transitive Z un
  refine ⟨du,⟨a,z,da,tr D du a da,az,hz,tr w (gh_union_omega Z real idx ad dc th un) z zw⟩,?_⟩
  obtain ⟨G,gf,go,law⟩ := gh_st_total_rank Z ord hz lo az part
  obtain ⟨Y,yp,test⟩ := gh_pc_or Z real ad dc th (cmp co.1 co.2.1)
    (gh_pc_and Z real ad dc th (gh_pc_not Z real ad dc th (gh_pc_subst Z real ad dc th co.1 sa))
      (gh_pc_subst Z real ad dc th co.2.1 sa))
  apply gh_union_of_norm Z real idx ad dc th un ord
  refine ⟨G,Y,gf,go,yp,?_⟩
  intro t tr' x xr y yr code
  have tf := fn0_of_function_l K ((real.2 t).mp tr')
  obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 (spl t tf) code
  exact (test t tf).trans (law _ _ xr yr).symm

#print axioms gh_st_partial_to_union
end UltimateL.Intro.RankMarker
