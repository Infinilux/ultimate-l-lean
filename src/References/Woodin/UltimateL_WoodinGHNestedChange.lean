import UltimateL_WoodinGHNestedRank
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

variable {R P V : M.Domain} (real : Baire_d J w R)
    (seed : Seed (M:=M) A R S) (lev : Ja_d (M:=M) S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)
    (br : M.MemberSubset B R) (v : Seed (M:=M) B R T)

include real seed lev ready br v in
/-- Even a completely external real seed has sufficient ordinal room.
The two applications of the rank lemma first bound its b-th layer,
then relative levels based on that layer. The actual certificates are
created by internal recursion for T itself. -/
theorem gh_nested_target_change (wb : M.mem w b) (bk : M.mem b β) :
    ∃ z, M.mem z β ∧ GhNestedTarget (M:=M) T b z := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su
    (fun i ik => ((ord i).mp ik).1) ready.2.1
  have wk := lim.1.transitive b bk w wb
  obtain ⟨Q,jq⟩ := ja_value_exists_l T P₀ b
  obtain ⟨d,db,V,rank,sub⟩ := gh_nested_rank_below Z lim tr lev ord cross wk
    (fun _ lk wk' _ rk => gh_club_seed_rank Z real br v lk wk' rk) bk jq
  have base k (_lk : M.IsLimitOrdinal k) (dk : M.mem d k) R' (rk : V_d J k R') :
      M.MemberSubset Q R' := fun y yq => v_transitive_l J rk V (ZF.v_mem_l J Z rank rk dk) y (sub y yq)
  have tq := ja_transitive_l T P₀ v.transitive jq
  have total i (ik : M.mem i β) := gh_nested_rank_total Z lim tr lev ord cross db base tq ik
  obtain ⟨p,pk,hp⟩ := total b bk
  obtain ⟨z,zk,hz⟩ := total p pk
  have ob := lim.1.mem bk
  have op := lim.1.mem pk
  have bz := gh_nested_height_base Z tq ob (ja_ordinal_subset_l P₀ v.transitive ob jq) op hz
  exact ⟨z,zk,bz,Q,jq,(fun y yb oy => gh_nested_height_base Z tq oy (tq y yb) op hz),
    fun i ib => gh_nested_run_below Z tq ob ib hp hz
      (gh_nested_run Z real.1 v.transitive lim wb bk jq total ib)⟩

include real seed lev ready br v in
/-- Native readiness at a fixed height is independent of the real-set
seed. No old-seed membership, AD, DC, or cofinality hypothesis. -/
theorem gh_nested_seed_change (jt : Ja_d (M:=M) T β V) :
    ∃ tv : M.mem T V, GhReadyAt (M:=M) T V tv := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  have wk := gh_native_ready_above_omega Z real seed lev tu su ready
  have lim := (gh_native_jensen_ready_height Z lev tu su ready).1
  have rt : M.mem R T := by
    obtain ⟨p,pr,t,pt,_⟩ := v
    exact t p pt R ((pr R).mpr (.inr rfl))
  refine gh_nested_values Z lim jt ?_ v.transitive real wk rt
  intro i ik
  obtain ⟨b,bk,wb,ib,_⟩ := gh_nested_larger Z lim v.transitive wk ik
  obtain ⟨z,zk,target⟩ := gh_nested_target_change Z real seed lev su ready br v wb bk
  exact ⟨z,zk,gh_nested_target_down Z (lim.1.mem bk) (lim.1.mem zk) ib target⟩

#print axioms gh_nested_target_change
#print axioms gh_nested_seed_change
end UltimateL.Intro.RankMarker
