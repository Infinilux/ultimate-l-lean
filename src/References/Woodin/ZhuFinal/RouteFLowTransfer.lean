import UltimateL_WoodinGHHfHeight
import UltimateL_WoodinGHPackCollect

namespace UltimateL.RouteA
open UltimateL.Intro
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


local_alias "P₀" => ZF.models_kpi_l Z

theorem low_actual_spaces {w R S b U α X E V A : M.Domain}
    (real : Baire_d J w R) (seed : Seed (M:=M) A R S)
    (lim : M.IsLimitOrdinal b) (lev : Ja_d (M:=M) S b U) (wb : M.mem w b)
    (xu : M.mem X U) (rel : Vr_d U α X) (suc : M.SuccessorOf α w)
    (space : GhRelativeAssignments Z U w X E) (rv : V_d J w V) :
    V_d J α X ∧ (∀ f, M.IsSetFunctionFromTo J f w X → M.mem f U) ∧
      ∀ f, M.mem f E ↔ M.IsSetFunctionFromTo J f w X := by
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,_,ps,_⟩ := seed
    exact tr p ps R ((pair R).mpr (.inr rfl))
  have ru := tu S (gh_club_seed_inside Z lim lev) R rs
  have wu := ja_ordinal_subset_l P₀ tr lim.1 lev.2 w wb
  have powers := fun (t : M.Domain) (h : M.MemberSubset t V) => gh_hf_powers Z real lim tr lev wb ru rv h
  obtain ⟨W,rW⟩ := ZF.v_exists_l J Z (rel.ordinal_l xu)
  have sub (y) (hy : M.mem y W) : M.MemberSubset y V := by
    obtain ⟨i,D,ia,ri,bd⟩ := (ZF.v_unfold_l J Z rW y).mp hy
    have iw : M.MemberSubset i w := by
      rcases ((suc i).mp ia).imp_right (Z.1.eq_of_same_members i w) with h | rfl
      · exact (real.1.isOrdinal K).transitive i h
      exact fun _ => id
    exact fun t ht => ZF.v_mono_l J Z ri rv iw t (bd t ht)
  have eq := vr_agree_l Z tu xu rW (fun y h => powers y (sub y h)) rel
  subst W
  have tx := v_transitive_l J rW
  obtain ⟨P,pu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim lev) wu xu
  have store (f) (ff : M.IsSetFunctionFromTo J f w X) : M.mem f U := by
    obtainₛ H,read := ⟪p ∈ V | ghPackEntry_sat_l(w,X,f,p)⟫
    have code (p) : M.mem p H ↔ GhPackEntry (M:=M) w X f p := by
      rw [read]
      refine ⟨And.right,fun h => ⟨?_,h⟩⟩
      obtain ⟨i,iw,v,_,pair,y,yx,_,vy⟩ := h
      exact ZF.v_kpair_mem_l Z (real.1.isLimitOrdinal K) rv (ZF.v_ordinal_subset_l J Z rv i iw) (sub y yx v vy) pair
    exact gh_pack_unpack Z tx lim tr lev wu xu pu prod ff code (powers H (fun p hp => ((read p).mp hp).1))
  exact ⟨rW,store,fun f => ⟨fun h => (space.2 f (tu E space.1 f h)).mp h,fun ff => (space.2 f (store f ff)).mpr ff⟩⟩
#print axioms low_actual_spaces
end UltimateL.RouteA
