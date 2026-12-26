import ColumnVpMenuPayoff
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

include Z in
theorem vp_menu_payoff_read {w R Q I V F one tc tb tz teq tl te tt ti tv o u play c s Y:M.Domain}
    (real:Baire_d J w R)(ow:M.mem o w)(uw:M.mem u w)(diff:u≠o)
    (pf:M.IsSetFunctionFromTo J play w Q)(ff:M.IsSetFunctionFromTo J F I V)
    (audit:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (os:Rd_entry_d one s play)
    (tags:∀t,List.Mem t [tc,tb,tz,teq,tl,te,tt,ti,tv]→M.mem t w)
    (nd:[tc,tb,tz,teq,tl,te,tt,ti,tv].Nodup)
    (source:∀s,M.mem s I→∃δ C B L z E T,VpMenuPacket F s δ C B L z E T∧
      ∀p k,Rd_entry_d p k T→∃j,M.mem j w∧∃n,M.mem n w∧KPair_d M k j n):
    VpMenuGood Z w R Y tc tb tz tl te tt ti tv o u c↔VpMenuPlayGood Z w R Y I F one play:=by
  have tiw:=tags ti (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))))
  have tvw:=tags tv (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _
    (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))))
  have idx:VpMenuIndexOK Z u c ti o↔M.mem s I:=vp_menu_read_index Z real.1 uw diff pf audit tiw ow ow ow os
  by_cases si:M.mem s I
  · obtain ⟨δ,C,B,L,z,E,T,pack,digits⟩:=source s si
    have move i (iw:M.mem i w):VpMenuMoveBit Z u c tv i↔VpMenuMoveOK w δ play i:=by
      obtain ⟨j,jw,sh⟩:=vp_shift2_exists real.1 iw
      obtain ⟨p,pQ,jp⟩:=pf.2.2 j jw
      exact (vp_menu_read_valid_move Z real.1 uw diff pf ff audit tvw iw si os pack jw sh jp nd).trans
        (vp_menu_move_plain Z pf jw sh jp).symm
    have bad:VpMenuBitBad Z w u c tv↔VpMenuFirstBad Z w δ play:=by
      constructor
      · rintro ⟨i,iw,earlier,bad,odd⟩
        exact ⟨i,iw,fun j ji=>(move j (real.1.transitive K i iw j ji)).mp (earlier j ji),
          fun h=>bad ((move i iw).mpr h),odd⟩
      · rintro ⟨i,iw,earlier,bad,odd⟩
        exact ⟨i,iw,fun j ji=>(move j (real.1.transitive K i iw j ji)).mpr (earlier j ji),
          fun h=>bad ((move i iw).mp h),odd⟩
    have oldRead tail (th:VpMenuTail w δ play tail):
        VpIndexedGood Z w R Y tc tb tz tl te tt u c↔VpPlayGood (M:=M) w R Y C B L z E T tail:=by
      have qf:=fn0_function_l K th.1
      have sh:∀i j p,M.mem i w→VpShift2 i j→Rd_entry_d i p tail→Rd_entry_d j p play:=by
        intro i j p iw sh ip
        obtain ⟨k,kw,hk⟩:=vp_shift2_exists real.1 iw
        have jw:=vp_shift2_unique Z hk sh ▸ kw
        exact (th.2 i iw j jw sh p (qf.output_mem_of_pairMember ip)).mp ip
      have mat:=vp_menu_matches Z real.1 uw diff pf qf ff audit si os pack sh tags nd
      obtain ⟨P,pr⟩:=vp_play_range_exists Z qf
      exact (vp_indexed_good_iff Z real qf digits mat pr).trans (vp_play_good_range Z pr).symm
    have legalGood:((∀i,M.mem i w→VpMenuMoveBit Z u c tv i)∧VpIndexedGood Z w R Y tc tb tz tl te tt u c)↔
        ∃tail,VpMenuTail w δ play tail∧VpPlayGood (M:=M) w R Y C B L z E T tail:=by
      constructor
      · rintro ⟨legal,good⟩
        obtain ⟨tail,th⟩:=vp_menu_tail_exists Z pf (fun i iw=>(move i iw).mp (legal i iw))
        exact ⟨tail,th,(oldRead tail th).mp good⟩
      · rintro ⟨tail,th,good⟩
        exact ⟨fun i iw=>(move i iw).mpr (vp_menu_tail_legal real.1 th i iw),(oldRead tail th).mpr good⟩
    refine Iff.trans ?_ (vp_menu_play_selected Z pf ff os si pack).symm
    change (¬VpMenuIndexOK Z u c ti o∨(VpMenuIndexOK Z u c ti o∧
      (VpMenuBitBad Z w u c tv∨((∀i,M.mem i w→VpMenuMoveBit Z u c tv i)∧VpIndexedGood Z w R Y tc tb tz tl te tt u c))))↔_
    constructor
    · intro good
      rcases good with no | ⟨_,h⟩
      · exact (no (idx.mpr si)).elim
      · rcases h with hb | hg
        · exact .inl (bad.mp hb)
        · exact .inr (legalGood.mp hg)
    · intro h
      rcases h with hb | hg
      · exact .inr ⟨idx.mpr si,.inl (bad.mpr hb)⟩
      · exact .inr ⟨idx.mpr si,.inr (legalGood.mpr hg)⟩
  · exact iff_of_true (.inl (fun h=>si (idx.mp h))) (vp_menu_play_invalid Z pf os si)

#print axioms vp_menu_payoff_read
end UltimateL.RouteCol
