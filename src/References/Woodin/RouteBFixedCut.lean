import RouteBFixedPresented
import UltimateL_WoodinGHIndexedGap
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gap_forces_unpresented_in_marked_level {w R θ I x f g A S U β E P₀ F₀ : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (lev : Ja_d S β U) (er : M.MemberSubset E R)
    (least : ∀ B,M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ M.mem a R ∧ M.mem b R ∧ ∃ c,GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ M.mem u v))
    (anchor : GhLiteralAnchors (M:=M) w R f g F₀) :
    ∃ B,M.mem B U ∧ M.MemberSubset B R ∧ ¬ GhPresented Z w R θ B := by
  obtain ⟨b,bc⟩ := (gh_fixed_min_native_cof_omega Z gap.real gap.dc gap.idx gap.finite gap.xr er least seed ar lev sU ready root wf read edge anchor).2.1
  apply Classical.byContradiction
  intro none
  obtain ⟨B,p,br,hit⟩ := presented_marked_payload_of_local_sets Z gap.real gap.idx gap.dc ar seed sU ready root gap.xr lev bc gap.ad gap.theta
    (fun C cU cr => Classical.byContradiction fun miss => none ⟨C,cU,cr,miss⟩)
  exact gap.miss ⟨decode,decode_closed,B,gh_trace_of_native_decoder_data Z gap.real gap.dc gap.idx gap.xr br decode decode_closed hit,p⟩

/-- The comparison with the first failed degree is an actual internal ordinal
comparison. No pointclass enumeration or external well-foundedness assumption. -/
theorem fixed_gap_first_unpresented_strict_below_first_omitted
    {w R θ I x f g A S U β E P₀ F₀ P α rank ζ : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (lev : Ja_d S β U) (er : M.MemberSubset E R)
    (least : ∀ B,M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ M.mem a R ∧ M.mem b R ∧ ∃ c,GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ M.mem u v))
    (anchor : GhLiteralAnchors (M:=M) w R f g F₀)
    (rw : RankedWadge (D:=M) w R P α rank) (cut : FirstOmitted U P rank ζ) (oz : M.IsOrdinal ζ) :
    ∃ δ C,M.mem δ ζ ∧ M.MemberSubset C R ∧ Rd_entry_d C δ rank ∧ ¬GhPresented Z w R θ C ∧
      ∀ j,M.mem j δ → ∀ B,M.MemberSubset B R → Rd_entry_d B j rank → GhPresented Z w R θ B := by
  obtain ⟨B,bU,br,no⟩ := gap_forces_unpresented_in_marked_level Z gap ar seed sU ready root lev er least wf read edge anchor
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev ut sU ready
  have rwCopy := rw
  obtain ⟨pow,oa,fn,_,_⟩ := rwCopy
  have bP := (pow B).mpr br
  obtain ⟨j,_ja,bj⟩ := fn.2.1 B bP
  have jz := rank_in_first_cut Z gap.real seed lim lev sU ready rw cut oz bU bP bj
  obtainₛ D,law := ⟪i ∈ ζ | ∃ C ∈ P,rd_entry0_sat_l(C,i,rank) ∧ ¬ GhPresented(w,R,θ,C)⟫
  obtain ⟨δ,dD,first⟩ := KP.mem_minimal_exists_d K ⟨j,(law j).mpr ⟨jz,B,bP,bj,no⟩⟩
  obtain ⟨dz,C,cP,cd,nC⟩ := (law δ).mp dD
  refine ⟨δ,C,dz,(pow C).mp cP,cd,nC,?_⟩
  intro i id B' br' bi
  exact Classical.byContradiction fun notP => first i ((law i).mpr ⟨oz.transitive δ dz i id,B',(pow B').mpr br',bi,notP⟩) id

#print axioms gap_forces_unpresented_in_marked_level
#print axioms fixed_gap_first_unpresented_strict_below_first_omitted
end UltimateL.RouteA

