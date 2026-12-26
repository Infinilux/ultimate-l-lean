import ColumnLCFDTailGame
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

include C data in
theorem tail_rows_at {i:M.Domain} (ik:M.mem i κ):
    ∃P Q,Rd_entry_d i P Past∧Rd_entry_d i Q Rows:=by
  obtain ⟨P,ip⟩:=(data.pd i).mp ik
  obtain ⟨Q,iq⟩:=(data.qd i).mp ik
  exact ⟨P,Q,ip,iq⟩

include C data real tags in
theorem tail_collect_proof {f:M.Domain} (resp:GhResponses (M:=M) w R Resp) (map:Map (M:=M) w R f)
    (win:∀p,M.mem p R→∀q,M.mem q R→Rd_entry_d q p f→
      ¬LCTailImproves C w R κ Past Rows Bad Resp a b t u p q):
    ∃s,M.mem s R∧LCTailSafe C w R Past Rows Bad Resp a b t u s∧
      ∀i,M.mem i κ→¬M.mem i Bad→LCTailHas C w R Past Rows Resp a b t u i s:=by
  obtain ⟨s,sr,sread⟩:=tail_hit_collect C real tags resp map
  have collect i (ik:M.mem i κ):LCTailHas C w R Past Rows Resp a b t u i s↔
      ∃x,M.mem x R∧∃p,M.mem p R∧Rd_entry_d x p f∧LCTailHas C w R Past Rows Resp a b t u i p:=by
    obtain ⟨P,Q,ip,iq⟩:=tail_rows_at C data ik
    exact (tail_has_read C data ip iq).trans ((sread P Q (data.qr i Q iq)).trans
      (exists_congr fun x=>and_congr_right fun _=>exists_congr fun p=>and_congr_right fun _=>
        and_congr_right fun _=>(tail_has_read C data (p:=p) ip iq).symm))
  have safe:LCTailSafe C w R Past Rows Bad Resp a b t u s:=by
    intro i ib h
    obtain ⟨q,qr,p,pr,qp,phit⟩:=(collect i (data.bad i ib)).mp h
    have psafe:LCTailSafe C w R Past Rows Bad Resp a b t u p:=Classical.byContradiction (fun h=>
      win p pr q qr qp (fun ps=>(h ps).elim))
    exact psafe i ib phit
  refine ⟨s,sr,safe,fun k kk kb=>?_⟩
  apply Classical.byContradiction
  intro no
  obtainₛ D,dr:=⟪i∈κ | i∉Bad∧¬LCTailHas(w,R,Past,Rows,Resp,a,b,t,u,i,s)⟫
  obtain ⟨i,id',least⟩:=data.ord.wellOrder.least D (fun i id'=>((dr i).mp id').1) ⟨k,(dr k).mpr ⟨kk,kb,no⟩⟩
  obtain ⟨ik,ib,miss⟩:=(dr i).mp id'
  obtain ⟨P,Q,ip,iq⟩:=tail_rows_at C data ik
  obtain ⟨x,xq⟩:=data.nonempty i Q iq
  have xr:=data.qr i Q iq x xq
  obtain ⟨q,qr,qread⟩:=tail_hit_add C real tags sr xr
  have add j (jk:M.mem j κ) P' Q' (jp:Rd_entry_d j P' Past) (jq:Rd_entry_d j Q' Rows):
      LCTailHas C w R Past Rows Resp a b t u j q↔M.mem x Q'∨LCTailHas C w R Past Rows Resp a b t u j s:=
    (tail_has_read C data jp jq).trans ((qread P' Q' (data.qr j Q' jq)).trans
      (or_congr Iff.rfl (tail_has_read C data jp jq).symm))
  have qsafe:LCTailSafe C w R Past Rows Bad Resp a b t u q:=by
    intro j jb jhit
    have jk:=data.bad j jb
    obtain ⟨P',Q',jp,jq⟩:=tail_rows_at C data jk
    rcases (add j jk P' Q' jp jq).mp jhit with xq'|sh
    · rcases data.ord.wellOrder.linear.compare i ik j jk with eq|ij|ji
      · exact ib ((Z.1.eq_of_same_members _ _ eq).symm ▸ jb)
      · exact (data.apart i j ij jk P Q Q' ip iq jq x xq').2 xq
      · exact (data.apart j i ji ik P' Q' Q jp jq iq x xq).2 xq'
    · exact safe j jb sh
  obtain ⟨p,pr,qp⟩:=map.1.2.1 q qr
  apply win p pr q qr qp
  intro _
  refine ⟨qsafe,fun j jk jb before=>?_⟩
  obtain ⟨P',Q',jp,jq⟩:=tail_rows_at C data jk
  rcases data.ord.wellOrder.linear.compare i ik j jk with eq|ij|ji
  · obtain rfl:= Z.1.eq_of_same_members _ _ eq
    obtain rfl:=data.qf.2 i Q Q' iq jq
    exact (add i ik P' Q jp iq).mpr (.inl xq)
  · exact (miss ((collect i ik).mpr ⟨q,qr,p,pr,qp,before i ij ib⟩)).elim
  · have old:LCTailHas C w R Past Rows Resp a b t u j s:=Classical.byContradiction (fun nh=>by
      rcases least j ((dr j).mpr ⟨jk,jb,nh⟩) with eq|ij
      · exact KP.mem_irrefl_d K i ((Z.1.eq_of_same_members _ _ eq) ▸ ji)
      · exact KP.mem_irrefl_d K i ((data.ord.mem ik).transitive j ji i ij))
    exact (add j jk P' Q' jp jq).mpr (.inr old)

#print axioms tail_collect_proof
end UltimateL.RouteCol.LCFD
