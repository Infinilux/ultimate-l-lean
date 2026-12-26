import ColumnReadyPrefixBelow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

include Z in
/-- Even if no complete wellfounded norm exists, two *actual*
downward-closed ordinal prefix certificates assign the same rank
to any common element. Thus bounded rank queries can be read from
all available prefix charts without selecting a complete witness. -/
theorem vp_prefix_common_value_unique {R C a b H G x i j : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (one : VpNormPrefix R C a H) (two : VpNormPrefix R C b G)
    (xi : Rd_entry_d x i H) (xj : Rd_entry_d x j G) : i=j := by
  have bound {c P y t} (h : VpNormPrefix R C c P) (yt : Rd_entry_d y t P) : M.mem y R∧M.mem t c := by
    obtain ⟨z,pair,zP⟩ := yt
    obtain ⟨v,vr,s,sc,pair'⟩ := h.1 z zP
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨vr,sc⟩
  have no {c d P Q} (oc : M.IsOrdinal c) (od : M.IsOrdinal d)
      (h : VpNormPrefix R C c P) (k : VpNormPrefix R C d Q)
      (y s t : M.Domain) (ys : Rd_entry_d y s P) (yt : Rd_entry_d y t Q) (st : M.mem s t) : False := by
    obtainₛ B,law := ⟪u∈c|∃v∈R,∃r∈d,rd_entry0_sat_l(v,u,P)∧rd_entry0_sat_l(v,r,Q)∧u∈r⟫
    have sb := (law s).mpr ⟨(bound h ys).2,y,(bound h ys).1,t,(bound k yt).2,ys,yt,st⟩
    obtain ⟨u,ub,least⟩ := KP.mem_minimal_exists_d K ⟨s,sb⟩
    obtain ⟨uc,v,vr,r,rd,vu,vrank,ur⟩ := (law u).mp ub
    have ud := od.transitive r rd u ur
    obtain ⟨z,zr,zu⟩ := k.2.1 u ud
    have zv := (k.2.2.1 z zr v vr u ud r rd zu vrank).mpr ur
    have nvz : ¬Rd_entry_d v z C := by
      intro vz
      have ru := (k.2.2.1 v vr z zr r rd u ud vrank zu).mp vz
      exact KP.mem_irrefl_d K r ((od.mem rd).transitive u ur r ru)
    obtain ⟨w,wc,zw⟩ := h.2.2.2 z zr v vr u uc vu nvz
    have wu := (h.2.2.1 z zr v vr w wc u uc zw vu).mp zv
    exact least w ((law w).mpr ⟨wc,z,zr,u,ud,zw,zu,wu⟩) wu
  rcases KP.ordinal_trichotomy_l K (oa.mem (bound one xi).2) (ob.mem (bound two xj).2) with eq|ij|ji
  · exact eq
  · exact (no oa ob one two x i j xi xj ij).elim
  · exact (no ob oa two one x j i xj xi ji).elim

#print axioms vp_prefix_common_value_unique
end UltimateL.RouteCol

