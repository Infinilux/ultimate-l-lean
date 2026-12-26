import ColumnVpMenuAuditRead
import ColumnVpIndexBack
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

set_predicate VpMenuMoveOK / vpMenuMoveOK_m (w δ play i) in M :=
  ⟪∃j∈w,VpShift2(i,j)∧∃p∈δ,rd_entry0_sat_l(j,p,play)⟫
set_predicate VpMenuFirstBad / vpMenuFirstBad_m (w δ play) in M using Z.1,J :=
  ⟪∃i∈w,(∀j∈i,VpMenuMoveOK(w,δ,play,j))∧¬VpMenuMoveOK(w,δ,play,i)∧¬Gm_even_d(w,i)⟫
set_predicate VpMenuTail / vpMenuTail_m (w δ play tail) in M :=
  ⟪Fn0_d(w,δ,tail)∧∀i∈w,∀j∈w,VpShift2(i,j)→∀p∈δ,
     (rd_entry0_sat_l(i,p,tail)↔rd_entry0_sat_l(j,p,play))⟫

/-- The UNIQUE fixed real-only test is the GLOBAL union Y, never the local
component payoff. Invalid selection or the first illegal II move gives I
the win; the legal tail is the old induced-output test into Y. -/
set_predicate VpMenuPlayGood / vpMenuPlayGood_m (w R Y I F one play) in M using Z,Z.1,J :=
  ⟪∃s,rd_entry0_sat_l(one,s,play)∧(s∉I∨
    (s∈I∧∃δ C B L z E T,VpMenuPacket(F,s,δ,C,B,L,z,E,T)∧
      (VpMenuFirstBad(w,δ,play)∨∃tail,VpMenuTail(w,δ,play,tail)∧VpPlayGood(w,R,Y,C,B,L,z,E,T,tail))))⟫

set_predicate VpMenuIndexOK / vpMenuIndexOK_m (u c ti o) in M using Z,J :=
  ⟪VpAuditRead(u,c,ti,o,o,o)⟫
set_predicate VpMenuMoveBit / vpMenuMoveBit_m (u c tv i) in M using Z,J :=
  ⟪VpAuditRead(u,c,tv,i,i,i)⟫
set_predicate VpMenuBitBad / vpMenuBitBad_m (w u c tv) in M using Z,Z.1,J :=
  ⟪∃i∈w,(∀j∈i,VpMenuMoveBit(u,c,tv,j))∧¬VpMenuMoveBit(u,c,tv,i)∧¬Gm_even_d(w,i)⟫
set_predicate VpMenuGood / vpMenuGood_m (w R Y tc tb tz tl te tt ti tv o u c) in M using Z,Z.1,J :=
  ⟪¬VpMenuIndexOK(u,c,ti,o)∨(VpMenuIndexOK(u,c,ti,o)∧
    (VpMenuBitBad(w,u,c,tv)∨((∀i∈w,VpMenuMoveBit(u,c,tv,i))∧VpIndexedGood(w,R,Y,tc,tb,tz,tl,te,tt,u,c))))⟫

include Z in
theorem vp_menu_move_plain {w Q δ play i j p:M.Domain}(pf:M.IsSetFunctionFromTo J play w Q)
    (jw:M.mem j w)(sh:VpShift2 i j)(jp:Rd_entry_d j p play):
    VpMenuMoveOK w δ play i↔M.mem p δ:=by
  constructor
  · rintro ⟨k,kw,sk,q,qd,kq⟩
    obtain rfl:=vp_shift2_unique Z sk sh
    obtain rfl:=pf.1.2 _ _ _ kq jp
    exact qd
  · intro pd
    exact ⟨j,jw,sh,p,pd,jp⟩

include Z in
theorem vp_menu_tail_exists {w Q δ play:M.Domain}(pf:M.IsSetFunctionFromTo J play w Q)
    (legal:∀i,M.mem i w→VpMenuMoveOK w δ play i):
    ∃tail,VpMenuTail w δ play tail:=by
  obtainₛ (point) tail,tf,tr:=⟪i∈w ↦ p∈δ | ∃j∈w,VpShift2(i,j)∧rd_entry0_sat_l(j,p,play)⟫ using J
  case value=>
    intro i iw
    obtain ⟨j,jw,sh,p,pd,jp⟩:=legal i iw
    exact ⟨p,pd,⟨j,jw,sh,jp⟩,fun q ⟨j',jw',sh',jq⟩=>by
      obtain rfl:=vp_shift2_unique Z sh' sh
      exact pf.1.2 _ _ _ jp jq⟩
  refine ⟨tail,fn0_of_function_l K tf,?_⟩
  intro i iw j jw sh p pd
  constructor
  · intro ip
    obtain ⟨_,j',jw',sh',jp⟩:=(tr i p).mp ip
    obtain rfl:=vp_shift2_unique Z sh' sh
    exact jp
  · intro jp
    exact (tr i p).mpr ⟨iw,j,jw,sh,jp⟩

omit Z in
theorem vp_menu_tail_legal {w δ play tail:M.Domain}(hw:M.IsOmega w)(h:VpMenuTail w δ play tail):
    ∀i,M.mem i w→VpMenuMoveOK w δ play i:=by
  intro i iw
  obtain ⟨p,pd,ip⟩:=h.1.2.1 i iw
  obtain ⟨j,jw,sh⟩:=vp_shift2_exists hw iw
  exact ⟨j,jw,sh,p,pd,(h.2 i iw j jw sh p pd).mp ip⟩

include Z in
theorem vp_menu_play_invalid {w R Y I F one play s Q:M.Domain}
    (_pf:M.IsSetFunctionFromTo J play w Q)(os:Rd_entry_d one s play)(bad:¬M.mem s I):
    VpMenuPlayGood Z w R Y I F one play:=⟨s,os,.inl bad⟩

include Z in
theorem vp_menu_play_selected {w R Y I F one play s Q V δ C B L z E T:M.Domain}
    (pf:M.IsSetFunctionFromTo J play w Q)(ff:M.IsSetFunctionFromTo J F I V)
    (os:Rd_entry_d one s play)(si:M.mem s I)(pack:VpMenuPacket F s δ C B L z E T):
    VpMenuPlayGood Z w R Y I F one play↔
      VpMenuFirstBad Z w δ play∨∃tail,VpMenuTail w δ play tail∧VpPlayGood (M:=M) w R Y C B L z E T tail:=by
  constructor
  · rintro ⟨s',os',good⟩
    obtain rfl:=pf.1.2 one s' s os' os
    rcases good with bad|⟨_,δ',C',B',L',z',E',T',pack',tail⟩
    · exact (bad si).elim
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=vp_menu_packet_unique Z ff pack' pack
      exact tail
  · intro good
    exact ⟨s,os,.inr ⟨si,δ,C,B,L,z,E,T,pack,good⟩⟩

#print axioms vp_menu_move_plain
#print axioms vp_menu_tail_exists
#print axioms vp_menu_tail_legal
#print axioms vp_menu_play_invalid
#print axioms vp_menu_play_selected
end UltimateL.RouteCol
