import ColumnVpMenuAuditMap
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3300000

set_predicate VpMenuCell / vpMenuCell_m (w I F one tc tb tz teq tl te tt ti tv play t i j n) in M using J :=
  ⟪∃s∈I,rd_entry0_sat_l(one,s,play) ∧
      (t=ti ∨ ∃δ C B L z E T,VpMenuPacket(F,s,δ,C,B,L,z,E,T) ∧
        ∃i'∈w,∃j'∈w,VpShift2(i,i')∧VpShift2(j,j')∧
          ∃p q,rd_entry0_sat_l(i',p,play) ∧ rd_entry0_sat_l(j',q,play) ∧
            ((t=tv∧p∈δ)∨VpAuditAtom(C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,t,p,q,j,n)))⟫

include Z in
theorem vp_menu_read_cell {w I F one tc tb tz teq tl te tt ti tv o u play c t i j n:M.Domain}
    (hw:M.IsOmega w)(uw:M.mem u w)(diff:u≠o)
    (audit:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (tw:M.mem t w)(iw:M.mem i w)(jw:M.mem j w)(nw:M.mem n w):
    VpAuditRead Z u c t i j n↔VpMenuCell (M:=M) w I F one tc tb tz teq tl te tt ti tv play t i j n:=by
  have kw k (quad:NatQuad Z t i j n k):M.mem k w:=by
    obtain ⟨l,⟨d,id,dl⟩,lk⟩:=quad
    have dw:=oc_pair_natural_l J Z hw iw jw id
    have lw:=oc_pair_natural_l J Z hw dw nw dl
    exact oc_pair_natural_l J Z hw tw lw lk
  constructor
  · rintro ⟨k,quad,ku⟩
    rcases (audit k (kw k quad) u uw).mp ku with ⟨_,h⟩|⟨eq,_⟩
    · obtain ⟨t',t'w,i',i'w,j',j'w,n',n'w,quad',h⟩:=h
      obtain ⟨rfl,rfl,rfl,rfl⟩:=nat_quad_injective Z quad quad'
      exact h
    · exact (diff (Z.1.eq_of_same_members _ _ eq)).elim
  · intro cell
    obtain ⟨k,kk,quad⟩:=nat_quad_exists Z hw tw iw jw nw
    exact ⟨k,quad,(audit k kk u uw).mpr (.inl ⟨fun _=>Iff.rfl,t,tw,i,iw,j,jw,n,nw,quad,cell⟩)⟩

include Z in
theorem vp_menu_read_index {w Q I F one tc tb tz teq tl te tt ti tv o u play c s i j n:M.Domain}
    (hw:M.IsOmega w)(uw:M.mem u w)(diff:u≠o)(pf:M.IsSetFunctionFromTo J play w Q)
    (audit:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (tiw:M.mem ti w)(iw:M.mem i w)(jw:M.mem j w)(nw:M.mem n w)(os:Rd_entry_d one s play):
    VpAuditRead Z u c ti i j n↔M.mem s I:=by
  refine (vp_menu_read_cell Z hw uw diff audit tiw iw jw nw).trans ⟨?_,?_⟩
  · rintro ⟨s',s'i,os',_⟩
    obtain rfl:=pf.1.2 one s' s os' os
    exact s'i
  · intro si
    exact ⟨s,si,os,.inl (fun _=>Iff.rfl)⟩

include Z in
/-- Exact literal per-row read. No component may be changed under a valid
selector, and the two tail coordinates refer to the same full play. -/
theorem vp_menu_read_tail_atom {w Q I V F one tc tb tz teq tl te tt ti tv o u play c s δ C B L z E T t i j n i' j' p q:M.Domain}
    (hw:M.IsOmega w)(uw:M.mem u w)(diff:u≠o)(pf:M.IsSetFunctionFromTo J play w Q)
    (ff:M.IsSetFunctionFromTo J F I V)
    (audit:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (tw:M.mem t w)(iw:M.mem i w)(jw:M.mem j w)(nw:M.mem n w)
    (si:M.mem s I)(os:Rd_entry_d one s play)(pack:VpMenuPacket F s δ C B L z E T)
    (i'w:M.mem i' w)(j'w:M.mem j' w)(shi:VpShift2 i i')(shj:VpShift2 j j')
    (ip:Rd_entry_d i' p play)(jq:Rd_entry_d j' q play):
    VpAuditRead Z u c t i j n↔ t=ti∨(t=tv∧M.mem p δ)∨VpAuditAtom (M:=M) C B L z E T tc tb tz teq tl te tt t p q j n:=by
  refine (vp_menu_read_cell Z hw uw diff audit tw iw jw nw).trans ⟨?_,?_⟩
  · rintro ⟨s',si',os',tag⟩
    obtain rfl:=pf.1.2 one s' s os' os
    rcases tag with h|⟨δ',C',B',L',z',E',T',pack',a,aw,b,bw,sha,shb,p',q',ap',bq',atom⟩
    · exact .inl (Z.1.eq_of_same_members _ _ h)
    · obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=vp_menu_packet_unique Z ff pack' pack
      obtain rfl:=vp_shift2_unique Z sha shi
      obtain rfl:=vp_shift2_unique Z shb shj
      obtain rfl:=pf.1.2 _ _ _ ap' ip
      obtain rfl:=pf.1.2 _ _ _ bq' jq
      rcases atom with ⟨eq',pd⟩|h
      · exact .inr (.inl ⟨Z.1.eq_of_same_members _ _ eq',pd⟩)
      · exact .inr (.inr h)
  · intro law
    refine ⟨s,si,os,?_⟩
    rcases law with rfl|⟨rfl,pd⟩|atom
    · exact .inl (fun _=>Iff.rfl)
    · exact .inr ⟨δ,C,B,L,z,E,T,pack,i',i'w,j',j'w,shi,shj,p,q,ip,jq,.inl ⟨fun _=>Iff.rfl,pd⟩⟩
    · exact .inr ⟨δ,C,B,L,z,E,T,pack,i',i'w,j',j'w,shi,shj,p,q,ip,jq,.inr atom⟩

include Z in
theorem vp_menu_read_valid_move {w Q I V F one tc tb tz teq tl te tt ti tv o u play c s δ C B L z E T i i' p:M.Domain}
    (hw:M.IsOmega w)(uw:M.mem u w)(diff:u≠o)(pf:M.IsSetFunctionFromTo J play w Q)(ff:M.IsSetFunctionFromTo J F I V)
    (audit:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (tvw:M.mem tv w)(iw:M.mem i w)(si:M.mem s I)(os:Rd_entry_d one s play)(pack:VpMenuPacket F s δ C B L z E T)
    (i'w:M.mem i' w)(shi:VpShift2 i i')(ip:Rd_entry_d i' p play)
    (nd:[tc,tb,tz,teq,tl,te,tt,ti,tv].Nodup):
    VpAuditRead Z u c tv i i i↔M.mem p δ:=by
  have h:=(vp_menu_read_tail_atom Z hw uw diff pf ff audit tvw iw iw iw si os pack i'w i'w shi shi ip ip).trans
    (or_congr Iff.rfl (or_congr Iff.rfl (vp_audit_atoms_plain Z)))
  simp_all [List.nodup_cons,eq_comm,not_or]

include Z in
/-- The old native `VpMatches` interface is preserved exactly on the single
actual shifted tail word. Tags ti/tv are disjoint from every original tag. -/
theorem vp_menu_matches {w Q Q' I V F one tc tb tz teq tl te tt ti tv o u play tail c s δ C B L z E T:M.Domain}
    (hw:M.IsOmega w)(uw:M.mem u w)(diff:u≠o)(pf:M.IsSetFunctionFromTo J play w Q)
    (qf:M.IsSetFunctionFromTo J tail w Q')(ff:M.IsSetFunctionFromTo J F I V)
    (audit:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (si:M.mem s I)(os:Rd_entry_d one s play)(pack:VpMenuPacket F s δ C B L z E T)
    (sh:∀i i' p,M.mem i w→VpShift2 i i'→Rd_entry_d i p tail→Rd_entry_d i' p play)
    (tags:∀t,List.Mem t [tc,tb,tz,teq,tl,te,tt,ti,tv]→M.mem t w)
    (nd:[tc,tb,tz,teq,tl,te,tt,ti,tv].Nodup):
    VpMatches Z w C B L z E T tc tb tz teq tl te tt u tail c:=by
  have atom {t i j n p q}(tw:M.mem t w)(iw:M.mem i w)(jw:M.mem j w)(nw:M.mem n w)
      (ip:Rd_entry_d i p tail)(jq:Rd_entry_d j q tail):
      VpAuditRead Z u c t i j n↔t=ti∨(t=tv∧M.mem p δ)∨
        (t=tc∧M.mem p C)∨(t=tb∧M.mem p B)∨(t=tz∧p=z)∨(t=teq∧p=q)∨
         (t=tl∧Rd_entry_d p q L)∨(t=te∧Rd_entry_d p q E)∨
           (t=tt∧∃k,KPair_d M k j n∧Rd_entry_d p k T):=by
    obtain ⟨i',i'w,shi⟩:=vp_shift2_exists hw iw
    obtain ⟨j',j'w,shj⟩:=vp_shift2_exists hw jw
    exact (vp_menu_read_tail_atom Z hw uw diff pf ff audit tw iw jw nw si os pack i'w j'w shi shj
      (sh i i' p iw shi ip) (sh j j' q jw shj jq)).trans
      (or_congr Iff.rfl (or_congr Iff.rfl (vp_audit_atoms_plain Z)))
  constructor
  · intro i p iw ip
    have h:=atom (tags tc (List.Mem.head _)) iw iw iw ip ip
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i p iw ip
    have h:=atom (tags tb (List.Mem.tail _ (List.Mem.head _))) iw iw iw ip ip
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i p iw ip
    have h:=atom (tags tz (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))) iw iw iw ip ip
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j p q iw jw ip jq
    have h:=atom (tags teq (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))) iw jw iw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j p q iw jw ip jq
    have h:=atom (tags tl (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))) iw jw iw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j p q iw jw ip jq
    have h:=atom (tags te (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))))) iw jw iw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]
  · intro i j n p iw jw nw ip
    obtain ⟨q,qQ,jq⟩:=qf.2.2 j jw
    have h:=atom (tags tt (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))))))) iw jw nw ip jq
    simp_all [List.nodup_cons,eq_comm,not_or]

#print axioms vp_menu_read_cell
#print axioms vp_menu_read_index
#print axioms vp_menu_read_tail_atom
#print axioms vp_menu_read_valid_move
#print axioms vp_menu_matches
end UltimateL.RouteCol
