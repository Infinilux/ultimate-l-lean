import ColumnZhuBoundedRealDeck
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.WeakCollapse
open InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.Effective
variable {L X:Structure.{0}}(ZL:L.Models ZF)(ZX:X.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP ZL)
set_option maxHeartbeats 6500000

include ZL ZX in
/-- Capturing one actual old code, not the whole set of old reals,
suffices to capture the fixed analytic condition. -/
theorem zhu_single_tree_code_capture (k:FullMap L X)
    {w F idx o c:L.Domain}{p:X.Domain}(sub:X.MemberSubset p (k.map F))
    (read:∀s,X.mem s (k.map F)→(X.mem s p↔∃i,X.mem i (k.map w)∧
      Rd_entry_d s i (k.map idx)∧Rd_entry_d i (k.map o) (k.map c))):
    ∃q:L.Domain,k.map q=p:=by
  obtain ⟨R,sing⟩:=KP.exists_singleton (ZF.modelsKP ZL) c
  have cR:=k.mem.mpr ((sing c).mpr rfl)
  exact eff_old_coded_tree_capture ZX ZL k sub ⟨k.map c,cR,read⟩

include ZL ZX in
/-- Literal fixed query packet: one missing tree field is reconstructed
from its old real code. All other fields have literal lower preimages. -/
theorem zhu_stable_packet_capture (k:FullMap L X)
    {a:Fin 18→X.Domain}{w F idx o c η:L.Domain}{deck packet:X.Domain}
    (pw:k.map w=a 0)(pF:k.map F=a 3)(pi:k.map idx=a 5)(po:k.map o=a 6)
    (sub:X.MemberSubset (a 14) (a 3))
    (code:∀s,X.mem s (a 3)→(X.mem s (a 14)↔∃i,X.mem i (a 0)∧
      Rd_entry_d s i (a 5)∧Rd_entry_d i (a 6) (k.map c)))
    (pins:∀i:Fin 18,i≠14→∃v:L.Domain,k.map v=a i)
    (pk:Rt_tuple_d a deck)(ηpk:KPair_d X packet (k.map η) deck):
    ∃a0:Fin 18→L.Domain,∃d p,
      (∀i,k.map (a0 i)=a i)∧Rt_tuple_d a0 d∧KPair_d L p η d∧
      k.map d=deck∧k.map p=packet:=by
  obtain ⟨q,qe⟩:=zhu_single_tree_code_capture ZL ZX k (p:=a 14) (w:=w) (F:=F) (idx:=idx) (o:=o)
    (c:=c) (pF.symm ▸ sub) (by rw [pw,pF,pi,po];exact code)
  have all i:∃v:L.Domain,k.map v=a i:=by
    by_cases h:i=14
    · exact ⟨q,h.symm ▸ qe⟩
    · exact pins i h
  let b:Fin 18→L.Domain:=fun i=>Classical.choose (all i)
  have be i:k.map (b i)=a i:=Classical.choose_spec (all i)
  obtain ⟨d,dp⟩:=rt_tuple_exists_l (ZF.modelsKP ZL) b
  have im:=zhu_trace_tuple_image k dp
  have de:k.map d=deck:=rt_tuple_unique_l ZX.1 ((funext be) ▸ im) pk
  obtain ⟨s,ss⟩:=KP.exists_singleton (ZF.modelsKP ZL) η
  obtain ⟨t,tt⟩:=KP.exists_pair (ZF.modelsKP ZL) η d
  obtain ⟨p,pr⟩:=KP.exists_pair (ZF.modelsKP ZL) s t
  have pp:KPair_d L p η d:=⟨s,t,ss,tt,pr⟩
  have pe:k.map p=packet:=kpair_unique_l X ZX.1 (de ▸ image_kpair_l k.map k.full pp) ηpk
  exact ⟨b,d,p,be,dp,pp,de,pe⟩
#print axioms zhu_single_tree_code_capture
#print axioms zhu_stable_packet_capture
end UltimateL.RouteCol
