import ColumnLCFDTailDiagonalProof
import ColumnLCFDGXSelectedDisjoint
import ColumnLCFDProxyCompareLarge
import ColumnLCFDJointReflection
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate LCProxyFibreMember / lcProxyFibreMember_m (D c e α r) in M using C,Z,I,Z.1 :=
  ⟪LCSelectedFibreMember(D,c,e,α,r)⟫

set_predicate LCProxyPriorClock / lcProxyPriorClock_m (H j a c) in M :=
  ⟪∃fin U pre,LCAt(H,j,fin,c,U)∧VpGrowRestriction(pre,H,j)∧LCClockLeast(pre,a)⟫

set_predicate LCProxyEarlierTail / lcProxyEarlierTail_m (D H h Good eη e r) in M using C,Z,I,Z.1 :=
  ⟪∃j a c g η α,LCProxyPriorClock(H,j,a,c)∧a∈Good∧rd_entry0_sat_l(a,g,h)∧LCProxyEtaRank(D,c,eη,η)∧
      α∈η∧(g=α∨g∈α)∧LCProxyFibreMember(D,c,e,α,r)⟫

set_predicate LCProxyDisjoint / lcProxyDisjoint_m (D H c h Good eη e) in M using C,Z,I,Z.1 :=
  ⟪∀r,LCProxyEarlierTail(D,H,h,Good,eη,e,r)→
      ∀η α,LCProxyEtaRank(D,c,eη,η)→α∈η→¬LCProxyFibreMember(D,c,e,α,r)⟫

set_predicate LCProxyClaimA / lcProxyClaimA_m (D H c h Good v) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A P a b t u extra,∃eη∈R,∃e∈R,kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,P,a,b,t,u,extra)∧GhSplit(w,v,eη,e)∧LCProxyDisjoint(D,H,c,h,Good,eη,e)⟫

noncomputable def claimA_schema:UnarySchema 8:=⟨closedₛ lcProxyClaimA_m (.bound 6) (.bound 5) (.bound 2) .newest (.bound 7) (.bound 3)⟩

include C in
theorem claimA_schema_read {D D0 ext w R θ A P a b t u extra H c h Good v eη e κ E2:M.Domain}
    (real:Baire_d I w R) (pad:KPair_d M D D0 ext)
    (pack:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (er:M.mem e R) (etar:M.mem eη R) (spl:GhSplit Z w v eη e):
    claimA_schema.denote (⟨fun i=>[κ,c,v,extra,H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h↔
      LCProxyDisjoint C D H c h Good eη e:=by
  have read:claimA_schema.denote (⟨fun i=>[κ,c,v,extra,H,D,Good,E2].get i,fun _=>D⟩:Env M 8) h↔LCProxyClaimA C D H c h Good v:=by
    simp only [claimA_schema,schema_eval,lcProxyClaimA_sat_l C];rfl
  refine read.trans ⟨?_,fun h=>⟨D0,ext,w,R,θ,A,P,a,b,t,u,extra,eη,etar,e,er,pad,pack,spl,h⟩⟩
  rintro ⟨D0',ext',w',R',θ',A',P',a',b',t',u',extra',eta',_,e',_,pad',pack',spl',h⟩
  obtain ⟨rfl,rfl⟩:=I.injective pad pad'
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C pack pack'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 spl spl'
  exact h

include C in
theorem proxy_fibre_read {D D0 ext w R θ A P a b t u extra F G U c e α r:M.Domain}
    (pad:KPair_d M D D0 ext) (pkt:LCProgramPacket (M:=M) D0 w R θ A P a b t u extra)
    (ct:M.mem c θ) (af:M.IsSetFunction I A) (pc:LCProxyCoding C w R A c P a b t u F G U):
    LCProxyFibreMember C D c e α r↔LCProxySelectedRow C D c e r∧M.mem α c∧M.mem r R∧Rd_entry_d r α G:=
  selected_fibre_read C pad pkt ct af pc


set_predicate LCProxyPastSet / lcProxyPastSet_m (D H h Good eη e Past) in M using C,Z,I,Z.1 :=
  ⟪∀r,r∈Past↔LCProxyEarlierTail(D,H,h,Good,eη,e,r)⟫
set_predicate LCProxyFibreSet / lcProxyFibreSet_m (D c e α Q) in M using C,Z,I,Z.1 :=
  ⟪∀r,r∈Q↔LCProxyFibreMember(D,c,e,α,r)⟫
set_predicate LCProxyTailLast / lcProxyTailLast_m (D H c h Good eη e e1 α) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A Resp a b t u extra Past Q η,kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,Resp,a,b,t,u,extra)∧LCProxyEtaRank(D,c,eη,η)∧α∈η∧
    LCProxyPastSet(D,H,h,Good,eη,e,Past)∧LCProxyFibreSet(D,c,e,α,Q)∧
    ¬LCTailHit(w,R,Past,Q,Resp,a,b,t,u,e1)∧
    ∀β∈η,α∈β→∃Q',LCProxyFibreSet(D,c,e,β,Q')∧LCTailHit(w,R,Past,Q',Resp,a,b,t,u,e1)⟫
set_predicate LCProxyClaimCMissing / lcProxyClaimCMissing_m (D H c h Good v) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A Resp a b t u extra,∃eη∈R,∃e∈R,∃e1∈R,∃q∈R,kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,Resp,a,b,t,u,extra)∧GhSplit(w,v,eη,q)∧GhSplit(w,q,e,e1)∧
    ¬∃α,LCProxyTailLast(D,H,c,h,Good,eη,e,e1,α)⟫
set_predicate LCProxyClaimCRead / lcProxyClaimCRead_m (D H c h Good v) in M using C,Z,I,Z.1 :=
  ⟪∃D0 ext w R θ A Resp a b t u extra,∃eη∈R,∃e∈R,∃e1∈R,∃fc∈R,∃q∈R,∃r∈R,kpair0_sat_l(D,D0,ext)∧
    LCProgramPacket(D0,w,R,θ,A,Resp,a,b,t,u,extra)∧GhSplit(w,v,eη,q)∧GhSplit(w,q,e,r)∧GhSplit(w,r,e1,fc)∧
    ∃α,LCProxyTailLast(D,H,c,h,Good,eη,e,e1,α)∧LCProxyCodeRank(D,c,fc,α)⟫

noncomputable def claimC_missing_schema:UnarySchema 8:=⟨closedₛ lcProxyClaimCMissing_m (.bound 6) (.bound 5) (.bound 2) .newest (.bound 7) (.bound 3)⟩
noncomputable def claimC_read_schema:UnarySchema 8:=⟨closedₛ lcProxyClaimCRead_m (.bound 6) (.bound 5) (.bound 2) .newest (.bound 7) (.bound 3)⟩

#print axioms claimA_schema_read
#print axioms proxy_fibre_read
#print axioms claimC_missing_schema
#print axioms claimC_read_schema
end UltimateL.RouteCol.LCFD
