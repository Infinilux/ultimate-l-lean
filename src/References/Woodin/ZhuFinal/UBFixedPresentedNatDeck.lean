import ColumnPresentedBisimulationFormula
import UltimateL_WoodinGHPackedPath
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1400000

/-- A single genuine packed real deck gives ordinal names of every
natural number in the presented ordinal. This is only countable
choice, paid by the original internal DC, not a selector of all
norm classes. The deck is independent of every raw HC input. -/
theorem vp_presented_nat_deck {w R η F f g:M.Domain}
    (real:Baire_d I w R) (dc:Dc_d I w) (idx:Kc_index_d I w f g)
    (_fn:M.IsSetFunctionFromTo I F R η) (onto:M.IsSetSurjectiveOnto I F R η)
    (sub:M.MemberSubset w η) :
    ∃c,M.mem c R∧∀n,M.mem n w→
      (∃p,M.mem p R∧GhPackedRow w f g c n p)∧
      ∀p,GhPackedRow w f g c n p→Rd_entry_d p n F := by
  obtainₛ U,un:=⟪w∪R⟫
  obtainₛ Q,rel,law := ⟪n,p ∈ U | n∈w∧p∈R∧rd_entry0_sat_l(p,n,F)⟫ using I
  have total n (nw:M.mem n w):∃p,M.mem p R∧Rd_entry_d n p Q:=by
    obtain ⟨p,pr,pn⟩:=onto n (sub n nw)
    exact ⟨p,pr,(law n p).mpr ⟨(un n).mpr (.inl nw),(un p).mpr (.inr pr),nw,pr,pn⟩⟩
  obtain ⟨H,hf,pass⟩:=dc_uniformize_l Z real.1 dc total
  have hf':M.IsSetFunctionFromTo I H w R:=fn0_function_l K hf
  obtain ⟨c,cr,read⟩:=gh_encode_packed_chart Z real idx hf'
  refine ⟨c,cr,?_⟩
  intro n nw
  refine ⟨?_,?_⟩
  · obtain ⟨p,pr,np⟩:=hf'.2.2 n nw
    exact ⟨p,pr,((read n p).mp np).2⟩
  · intro p row
    exact ((law n p).mp (pass n p ((read n p).mpr ⟨nw,row⟩))).2.2.2.2

#print axioms vp_presented_nat_deck
end UltimateL.RouteCol
