import RouteCMarkedBound
import UltimateL_WoodinSteelRankedCut
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 2400000 in
theorem marked_minimum_exact_first_omitted_selfdual
    {w R θ I x f g A S U β E P₀ F₀ P α rk ζ : M.Domain}
    (gap : GhIndexedGap Z w R θ I x f g)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (sU : M.mem S U) (ready : GhReadyAt S U sU) (root : GhNativeRootDecoder U x decode)
    (lev : Ja_d S β U) (er : M.MemberSubset E R)
    (least : ∀ B,M.MemberSubset B R → GhFixedGoal (M:=M) x f g B R → GhSignedReducible Z R I E B)
    (wf : Wc_map_d R P₀ U F₀)
    (read : ∀ a b,Rd_entry_d a b P₀ ↔ M.mem a R ∧ M.mem b R ∧ ∃ c,GhCodePair w f g a b c ∧ M.mem c E)
    (edge : ∀ a b u v,Rd_entry_d a u F₀ → Rd_entry_d b v F₀ → (Rd_entry_d a b P₀ ↔ M.mem u v))
    (anchor : GhLiteralAnchors (M:=M) w R f g F₀)
    (rw : RankedWadge (D:=M) w R P α rk) (cut : FirstOmitted U P rk ζ) (oz : M.IsOrdinal ζ) :
    Rd_entry_d E ζ rk ∧
     (∀ Ebar,Cm_d R E Ebar → WadgeRed w R E Ebar) ∧
      ∃ B,M.MemberSubset B R ∧ GhNativeDecoderData w R f g x B decode ∧
        Rd_entry_d B ζ rk ∧ (∀ C,Rd_entry_d C ζ rk → WadgeRed w R B C) := by
  obtain ⟨b,co⟩ := (gh_fixed_min_native_cof_omega Z gap.real gap.dc gap.idx gap.finite gap.xr er least seed ar lev sU ready root wf read edge anchor).2.1
  obtain ⟨B,br,nat,upper⟩ := clopen_marked_payload Z gap.real gap.idx gap.dc ar seed sU ready root gap.xr lev co rw cut oz
  have ok := gh_trace_of_native_decoder_data Z gap.real gap.dc gap.idx gap.xr br decode decode_closed nat
  have eb := least B br ok
  have rS : M.mem R S := by
    obtain ⟨p,pa,tc⟩ := seed;exact tc.1 p tc.2.1 R ((pa R).mpr (.inr rfl))
  have all := wf.transitive R (wf.transitive S sU R rS)
  have choice := gh_choice_of_dc Z gap.real.1 ⟨x,gap.xr⟩ gap.dc
  have mark := gh_literal_anchors_mark Z gap.real choice all wf edge anchor
  have eP := (rw.1 E).mpr er
  have bP := (rw.1 B).mpr br
  obtain ⟨j,ja,ej⟩ := rw.2.2.1.2.1 E eP
  obtain ⟨i,ia,bi⟩ := rw.2.2.1.2.1 B bP
  obtain ⟨pow,oa,fn,onto,cmp⟩ := id rw
  have ge : ¬M.mem j ζ := by
    intro jz
    obtain ⟨H,hU,hP,hj⟩ := cut.1 j jz
    have lt := gh_marked_strict_above_level Z gap.real gap.idx choice wf edge read mark sU rS ready seed.transitive er hU
    exact KP.mem_irrefl_d K j ((cmp H hP E eP j ja j ja hj ej).mp lt)
  have ge' : ¬ M.mem i j := fun ij =>
    gh_not_reverse_of_wadge_strict Z gap.real gap.finite er ((cmp B bP E eP i ia j ja bi ej).mpr ij) eb
  have za : M.mem ζ α := by
    rcases KP.ordinal_trichotomy_l K oz (oa.mem ja) with eq|zj|jz
    · exact eq.symm ▸ ja
    · exact oa.transitive j ja ζ zj
    · exact (ge jz).elim
  obtain ⟨C,cP,cz⟩ := onto ζ za
  have le' : ¬ M.mem ζ i := fun zi =>
    ((cmp C cP B bP ζ za i ia cz bi).mpr zi).2 (upper C cz)
  have eqj : j=ζ := by
    rcases KP.ordinal_trichotomy_l K (oa.mem ja) oz with eq|jz|zj
    · exact eq
    · exact (ge jz).elim
    · rcases KP.ordinal_trichotomy_l K (oa.mem ia) (oa.mem ja) with eq|ij|ji
      · exact (le' (eq.symm ▸ zj)).elim
      · exact (ge' ij).elim
      · exact (le' ((oa.mem ia).transitive j ji ζ zj)).elim
  have eqi : i=ζ := by
    rcases KP.ordinal_trichotomy_l K (oa.mem ia) oz with eq|iz|zi
    · exact eq
    · exact (ge' (eqj.symm ▸ iz)).elim
    · exact (le' zi).elim
  obtain rfl := eqj
  have be := upper E ej
  refine ⟨ej,?_,B,br,nat,eqi ▸ bi,upper⟩
  intro Ebar cc
  have cp := (pow Ebar).mpr (fun y h=>((cc y).mp h).1)
  obtain ⟨l,_,e'l⟩ := fn.2.1 Ebar cp
  have same := ranked_wadge_complement Z rw cc ej e'l
  rcases (gh_signed_iff_either_reduces Z gap.real gap.finite er).mp eb with pos|neg
  · exact reduces_trans Z gap.real pos (upper Ebar (same.symm ▸ e'l))
  · exact reduces_of_flip_compl (flip_trans_reduces Z gap.real neg be)
      (fun y yr=>(cc y).trans (and_iff_right yr))

#print axioms marked_minimum_exact_first_omitted_selfdual
end UltimateL.RouteA

