import ColumnVpMenuPayoffRead
import ColumnVpGameDetermined
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3800000

include Z in
theorem vp_menu_finite_nat_bound {w:M.Domain}(hw:M.IsOmega w)(l:List M.Domain)
    (all:∀a,List.Mem a l→M.mem a w):∃m,M.mem m w∧∀a,List.Mem a l→M.mem a m:=by
  induction l with
  |nil=>
    obtain ⟨o,_,ow⟩:=hw.1.1
    exact ⟨o,ow,fun _ h=>False.elim (List.not_mem_nil h)⟩
  |cons a l ih=>
    obtain ⟨m,mw,mb⟩:=ih (fun t tmem=>all t (List.Mem.tail _ tmem))
    have aw:=all a (List.Mem.head _)
    obtain ⟨r,sr,rw⟩:=hw.1.2 a aw
    have ord:=hw.isOrdinal K
    rcases KP.ordinal_trichotomy_l K (ord.mem aw) (ord.mem mw) with eq|lt|gt
    · subst m
      exact ⟨r,rw,fun t tm=>(List.mem_cons.mp tm).elim (fun e=>e.symm▸sr.predecessor_mem) (fun h=>(sr t).mpr (.inl (mb t h)))⟩
    · exact ⟨m,mw,fun t tm=>(List.mem_cons.mp tm).elim (fun e=>e.symm▸lt) (mb t)⟩
    · exact ⟨r,rw,fun t tm=>(List.mem_cons.mp tm).elim (fun e=>e.symm▸sr.predecessor_mem)
        (fun h=>(sr t).mpr (.inl ((ord.mem aw).transitive m gt t (mb t h))))⟩

private theorem vp_menu_append_two_nodup {α:Type} (l:List α) (i j:α)
    (nd:l.Nodup)(di:∀t,List.Mem t l→t≠i)(dj:∀t,List.Mem t l→t≠j)(ne:i≠j):
    (l++[i,j]).Nodup:=by
  induction l with
  |nil=>simp [List.nodup_cons,ne]
  |cons a l ih=>
    have nd' := List.nodup_cons.mp nd
    apply List.nodup_cons.mpr
    refine ⟨?_,ih nd'.2 (fun t tm=>di t (List.Mem.tail _ tm)) (fun t tm=>dj t (List.Mem.tail _ tm))⟩
    intro h
    rcases List.mem_append.mp h with al|last
    · exact nd'.1 al
    · rcases List.mem_cons.mp last with e|r
      · exact di a (List.Mem.head _) e
      · exact dj a (List.Mem.head _) (List.mem_singleton.mp r)

include Z in
theorem vp_menu_nine_tags {w:M.Domain}(hw:M.IsOmega w):
    ∃tc tb tz teq tl te tt ti tv,
      (∀t,List.Mem t [tc,tb,tz,teq,tl,te,tt,ti,tv]→M.mem t w)∧
      [tc,tb,tz,teq,tl,te,tt,ti,tv].Nodup∧M.mem tc w∧M.mem tb w∧tb≠tc:=by
  obtain ⟨tc,tb,tz,teq,tl,te,tt,tags,nd,ow,uw,diff⟩:=vp_seven_tags Z hw
  let l:List M.Domain:=[tc,tb,tz,teq,tl,te,tt]
  obtain ⟨ti,tiw,bound⟩:=vp_menu_finite_nat_bound Z hw l tags
  obtain ⟨tv,sv,tvw⟩:=hw.1.2 ti tiw
  have dis_i t (tm:List.Mem t l):t≠ti:=fun eq=>KP.mem_irrefl_d K ti (eq ▸ bound t tm)
  have dis_v t (tm:List.Mem t l):t≠tv:=fun eq=>KP.mem_irrefl_d K tv
    (eq ▸ ((hw.isOrdinal K).mem tvw).transitive ti sv.predecessor_mem t (bound t tm))
  have neq:ti≠tv:=fun eq=>KP.mem_irrefl_d K tv (eq ▸ sv.predecessor_mem)
  have ext : (l++[ti,tv]).Nodup:=vp_menu_append_two_nodup l ti tv nd dis_i dis_v neq
  refine ⟨tc,tb,tz,teq,tl,te,tt,ti,tv,?_,ext,ow,uw,diff⟩
  intro t tm
  change List.Mem t (l++[ti,tv]) at tm
  rcases List.mem_append.mp tm with old|last
  · exact tags t old
  · rcases List.mem_cons.mp last with e|last
    · exact e.symm▸tiw
    · exact (List.mem_singleton.mp last).symm▸tvw

include Z in
/-- Actual determinacy of the ONE bounded ordinal menu game with global Y.
The actual winning strategy is on the entire literal η alphabet. -/
theorem vp_menu_determined {w R η Words I F V one Y:M.Domain}
    (real:Baire_d J w R)(fs:Fseq_space_d J w η Words)(det:OrdinalPullbackDetAt Z w η R)
    (ff:M.IsSetFunctionFromTo J F I V)(onew:M.mem one w)
    (source:∀s,M.mem s I→∃δ C B L z E T,VpMenuPacket F s δ C B L z E T∧
      ∀p k,Rd_entry_d p k T→∃j,M.mem j w∧∃n,M.mem n w∧KPair_d M k j n):
    ∃ b:Bool,∃σ,OrdWinner Z b w η Words σ (VpMenuPlayGood Z w R Y I F one):=by
  obtain ⟨tc,tb,tz,teq,tl,te,tt,ti,tv,tags,nd,ow,uw,diff⟩:=vp_menu_nine_tags Z real.1
  obtain ⟨U,runs⟩:=ZF.exists_functionSpace Z J w η
  obtain ⟨π,pf,cont,audit⟩:=vp_menu_audit_map Z real onew ow uw runs
    (I:=I) (F:=F) (tc:=tc) (tb:=tb) (tz:=tz) (teq:=teq) (tl:=tl) (te:=te) (tt:=tt) (ti:=ti) (tv:=tv)
  obtainₛ D,dr:=⟪c∈R | VpMenuGood(w,R,Y,tc,tb,tz,tl,te,tt,ti,tv,tc,tb,c)⟫
  have pay p (fn:Fn0_d w η p):PullPay π D p↔VpMenuPlayGood Z w R Y I F one p:=by
    have pF:=fn0_function_l K fn
    obtain ⟨c,cr,pc⟩:=pf.2.2 p ((runs p).mpr pF)
    obtain ⟨s,sQ,os⟩:=pF.2.2 one onew
    have h:=vp_menu_payoff_read Z real ow uw diff pF ff (audit p c pc) os tags nd source (Y:=Y)
    exact ⟨fun ⟨d,dd,pd⟩=>by
      have eq:d=c:=pf.1.2 _ _ _ pd pc
      exact h.mp ((dr c).mp (eq▸dd)).2,
      fun good=>⟨c,(dr c).mpr ⟨cr,h.mpr good⟩,pc⟩⟩
  obtain ⟨b,σ,win⟩:=det D (fun c h=>((dr c).mp h).1) U runs Words fs π (fn0_of_function_l K pf) cont
  refine ⟨b,σ,win.1,?_⟩
  intro p fn follow
  have h:=win.2 p fn follow
  cases b
  · exact fun good=>h ((pay p fn).mpr good)
  · exact (pay p fn).mp h

#print axioms vp_menu_finite_nat_bound
#print axioms vp_menu_nine_tags
#print axioms vp_menu_determined
end UltimateL.RouteCol
