import UltimateL_WoodinGHBoundedLayerRank

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

/- A purely ordinal closure criterion for the actual native Ready, not
just an ambient assertion that the external Ja values exist. -/
variable (real : Baire_d J w R) (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal β) (wb : M.mem w β) (arith : GhLayerArithmetic Z w β)

include Z real ar seed lim wb arith in
theorem gh_layer_nested_target (ib : M.mem i β) :
    ∃ z, M.mem z β ∧ GhNestedTarget (M:=M) S i z := by
  have tr := seed.transitive
  obtain ⟨b,bk,wi,ii,B,jb,tb,_,_⟩ := gh_nested_larger Z lim tr wb ib
  obtain ⟨d,db,V,v,sub⟩ := gh_layer_low Z lim real.1 arith wb
    (fun _ lh wh _ rank => gh_club_seed_rank Z real ar seed lh wh rank) bk jb
  have base (k : M.Domain) (_ : M.IsLimitOrdinal k) (dk : M.mem d k)
      (W : M.Domain) (rank : V_d J k W) : M.MemberSubset B W :=
    v_transitive_l J rank B (v_subset_mem_l J rank (ZF.v_mem_l J Z v rank dk) sub)
  have total (j : M.Domain) (jk : M.mem j β) :=
    gh_layer_height Z lim real.1 arith db base tb jk
  obtain ⟨p,pk,hp⟩ := total b bk
  obtain ⟨z,zk,hz⟩ := total p pk
  have ob := lim.1.mem bk
  have op := lim.1.mem pk
  have bz := gh_nested_height_base Z tb ob (ja_ordinal_subset_l P₀ tr ob jb) op hz
  refine ⟨z,zk,gh_nested_target_down Z ob (lim.1.mem zk) ii ?_⟩
  exact ⟨bz,B,jb,(fun x xb ox => gh_nested_height_base Z tb ox (tb x xb) op hz),
    fun j ij => gh_nested_run_below Z tb ob ij hp hz
      (gh_nested_run Z real.1 tr lim wi bk jb total ij)⟩

include Z real ar seed lim wb arith in
theorem gh_layer_ready_of_arithmetic (lev : Ja_d (M:=M) S β U) :
    ∃ su : M.mem S U, GhReadyAt (M:=M) S U su := by
  have rs : M.mem R S := by
    obtain ⟨p,pr,tr,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  exact gh_nested_values Z lim lev (fun _ => gh_layer_nested_target Z real ar seed lim wb arith)
    seed.transitive real wb rs

#print axioms gh_layer_nested_target
#print axioms gh_layer_ready_of_arithmetic
end UltimateL.Intro.RankMarker
