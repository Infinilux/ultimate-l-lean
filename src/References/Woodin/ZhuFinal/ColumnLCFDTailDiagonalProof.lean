import ColumnLCFDTailCollectProof
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
variable {w R κ Bad Past Rows Resp a b t u:M.Domain}
variable (data:TailData C R κ Bad Past Rows)
variable (real:Baire_d I w R) (tags:GhTags (M:=M) R a b t u)

include C data real tags in
theorem tail_diagonal_proof {f:M.Domain} (resp:GhResponses (M:=M) w R Resp) (map:Map (M:=M) w R f)
    (win:∀p,M.mem p R→∀q,M.mem q R→Rd_entry_d p q f→
      LCTailImproves C w R κ Past Rows Bad Resp a b t u p q):
    ∃s,M.mem s R∧LCTailSafe C w R Past Rows Bad Resp a b t u s∧
      ∀i,M.mem i κ→¬M.mem i Bad→LCTailHas C w R Past Rows Resp a b t u i s:=by
  obtain ⟨s,sr,sread⟩:=tail_hit_final C real tags resp map
  have final i (ik:M.mem i κ) P Q (ip:Rd_entry_d i P Past) (iq:Rd_entry_d i Q Rows):
      LCTailHas C w R Past Rows Resp a b t u i s↔∃x,M.mem x Q∧∃r,M.mem r R∧GhTagPair Z w R t r x s∧
        ∃p,M.mem p R∧Rd_entry_d r p f∧LCTailHas C w R Past Rows Resp a b t u i p:=
    (tail_has_read C data ip iq).trans ((sread P Q (data.qr i Q iq)).trans
      (exists_congr fun x=>and_congr_right fun _=>exists_congr fun r=>and_congr_right fun _=>
        and_congr_right fun _=>exists_congr fun p=>and_congr_right fun _=>
          and_congr_right fun _=>(tail_has_read C data ip iq (p:=p)).symm))
  have guard {r x:M.Domain} (rr:M.mem r R) (xr:M.mem x R) (tag:GhTagPair Z w R t r x s)
      j P Q (jp:Rd_entry_d j P Past) (jq:Rd_entry_d j Q Rows):
      LCTailHas C w R Past Rows Resp a b t u j r↔
        ¬M.mem x P∧¬M.mem x Q∧LCTailHas C w R Past Rows Resp a b t u j s:=
    (tail_has_read C data jp jq).trans ((tail_hit_guard C real tags sr xr rr tag P Q (data.qr j Q jq)).trans
      (and_congr_right fun _=>and_congr_right fun _=>(tail_has_read C data jp jq).symm))
  have safe:LCTailSafe C w R Past Rows Bad Resp a b t u s:=by
    intro k kb khit
    obtainₛ D,dr:=⟪i∈Bad | LCTailHas(w,R,Past,Rows,Resp,a,b,t,u,i,s)⟫
    obtain ⟨i,id',least⟩:=data.ord.wellOrder.least D (fun i id'=>data.bad i ((dr i).mp id').1)
      ⟨k,(dr k).mpr ⟨kb,khit⟩⟩
    obtain ⟨ib,ihit⟩:=(dr i).mp id'
    have ik:=data.bad i ib
    obtain ⟨P,Q,ip,iq⟩:=tail_rows_at C data ik
    obtain ⟨x,xq,r,rr,tag,p,pr,rp,phit⟩:=(final i ik P Q ip iq).mp ihit
    have xr:=data.qr i Q iq x xq
    have rsafe:LCTailSafe C w R Past Rows Bad Resp a b t u r:=by
      intro j jb jhit
      have jk:=data.bad j jb
      obtain ⟨P',Q',jp,jq⟩:=tail_rows_at C data jk
      obtain ⟨np,nq,sh⟩:=(guard rr xr tag j P' Q' jp jq).mp jhit
      rcases data.ord.wellOrder.linear.compare i ik j jk with eq|ij|ji
      · obtain rfl:=Z.1.eq_of_same_members _ _ eq
        obtain rfl:=data.qf.2 i Q Q' iq jq
        exact nq xq
      · exact np (data.behind i j ij jb P' Q jp iq x xq)
      · rcases least j ((dr j).mpr ⟨jb,sh⟩) with eq|ij
        · exact KP.mem_irrefl_d K i ((Z.1.eq_of_same_members _ _ eq) ▸ ji)
        · exact KP.mem_irrefl_d K i ((data.ord.mem ik).transitive j ji i ij)
    exact (win r rr p pr rp rsafe).1 i ib phit
  refine ⟨s,sr,safe,fun k kk kb=>?_⟩
  apply Classical.byContradiction
  intro no
  obtainₛ D,dr:=⟪i∈κ | i∉Bad∧¬LCTailHas(w,R,Past,Rows,Resp,a,b,t,u,i,s)⟫
  obtain ⟨i,id',least⟩:=data.ord.wellOrder.least D (fun i id'=>((dr i).mp id').1) ⟨k,(dr k).mpr ⟨kk,kb,no⟩⟩
  obtain ⟨ik,ib,miss⟩:=(dr i).mp id'
  obtain ⟨P,Q,ip,iq⟩:=tail_rows_at C data ik
  obtain ⟨x,xq⟩:=data.nonempty i Q iq
  have xr:=data.qr i Q iq x xq
  obtain ⟨r,rr,tag⟩:=gh_tag_pair Z real tags.tr xr sr
  obtain ⟨p,pr,rp⟩:=map.1.2.1 r rr
  have rsafe:LCTailSafe C w R Past Rows Bad Resp a b t u r:=by
    intro j jb jhit
    obtain ⟨P',Q',jp,jq⟩:=tail_rows_at C data (data.bad j jb)
    exact safe j jb ((guard rr xr tag j P' Q' jp jq).mp jhit).2.2
  have phit: LCTailHas C w R Past Rows Resp a b t u i p :=(win r rr p pr rp rsafe).2 i ik ib (fun j ji jb=>by
    have jk:=data.ord.transitive i ik j ji
    obtain ⟨P',Q',jp,jq⟩:=tail_rows_at C data jk
    have sh:LCTailHas C w R Past Rows Resp a b t u j s:=Classical.byContradiction (fun nh=>by
      rcases least j ((dr j).mpr ⟨jk,jb,nh⟩) with eq|ij
      · exact KP.mem_irrefl_d K i ((Z.1.eq_of_same_members _ _ eq) ▸ ji)
      · exact KP.mem_irrefl_d K i ((data.ord.mem ik).transitive j ji i ij))
    obtain ⟨np,nq⟩:=data.apart j i ji ik P' Q' Q jp jq iq x xq
    exact (guard rr xr tag j P' Q' jp jq).mpr ⟨np,nq,sh⟩)
  exact miss ((final i ik P Q ip iq).mpr ⟨x,xq,r,rr,tag,p,pr,rp,phit⟩)

include C data real tags in
/-- The native tail computation in 5.32 Claim B, for one exact finite
    payload of disjoint tail rows. Determinacy is required only for this
    literal payoff, not for any additional game. -/
theorem tail_computation {V Tfin:M.Domain} (space:Fseq_space_d I w w Tfin)
    (resp:GhResponses (M:=M) w R Resp) (pay:LCTailPayoff C w R κ Past Rows Bad Resp a b t u V)
    (det:Det_d I w R Tfin V):
    ∃s,M.mem s R∧LCTailSafe C w R Past Rows Bad Resp a b t u s∧
      ∀i,M.mem i κ→¬M.mem i Bad→LCTailHas C w R Past Rows Resp a b t u i s:=by
  rcases tail_game_responses C real space pay det with ⟨f,map,win⟩|⟨f,map,win⟩
  · exact tail_collect_proof C data real tags resp map win
  · exact tail_diagonal_proof C data real tags resp map win

#print axioms tail_diagonal_proof
#print axioms tail_computation
end UltimateL.RouteCol.LCFD
