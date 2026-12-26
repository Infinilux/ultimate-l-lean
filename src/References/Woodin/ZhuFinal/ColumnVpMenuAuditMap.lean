import ColumnVpMenuAuditSyntax
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

include Z in
theorem vp_menu_prefix_bound {w r one:M.Domain}(hw:M.IsOmega w)(rw:M.mem r w)(ow:M.mem one w):
    ∃m,M.mem m w∧M.mem one m∧∀i i',M.mem i r→VpShift2 i i'→M.mem i' m:=by
  obtain ⟨r',r'w,shift⟩:=vp_shift2_exists hw rw
  obtain ⟨o',so,o'w⟩:=hw.1.2 one ow
  have oo:=hw.isOrdinal K
  have or':=oo.mem r'w
  have oo':=oo.mem ow
  rcases KP.ordinal_trichotomy_l K or' oo' with eq|lt|gt
  · refine ⟨o',o'w,so.predecessor_mem,fun i i' ir sh=>?_⟩
    exact (so i').mpr (.inl (eq ▸ vp_shift2_lt Z hw rw ir sh shift))
  · refine ⟨o',o'w,so.predecessor_mem,fun i i' ir sh=>?_⟩
    exact (so i').mpr (.inl (oo'.transitive r' lt i' (vp_shift2_lt Z hw rw ir sh shift)))
  · exact ⟨r',r'w,gt,fun i i' ir sh=>vp_shift2_lt Z hw rw ir sh shift⟩

include Z in
theorem vp_menu_audit_prefix_at {w Q I F one tc tb tz teq tl te tt ti tv p q r m k:M.Domain}
    (hw:M.IsOmega w)(pf:M.IsSetFunctionFromTo J p w Q)(qf:M.IsSetFunctionFromTo J q w Q)
    (rw:M.mem r w)(kr:M.mem k r)(oneM:M.mem one m)
    (bound:∀i i',M.mem i r→VpShift2 i i'→M.mem i' m)
    (eq:PrefixEq (D:=M) m Q p q):
    VpMenuAuditAt Z w I F one tc tb tz teq tl te tt ti tv p k↔
    VpMenuAuditAt Z w I F one tc tb tz teq tl te tt ti tv q k:=by
  have transfer (a b:M.Domain)(af:M.IsSetFunctionFromTo J a w Q)(e:PrefixEq (D:=M) m Q a b):
      VpMenuAuditAt Z w I F one tc tb tz teq tl te tt ti tv a k→
      VpMenuAuditAt Z w I F one tc tb tz teq tl te tt ti tv b k:=by
    rintro ⟨t,tw,i,iw,j,jw,n,nw,quad,s,si,os,tag⟩
    refine ⟨t,tw,i,iw,j,jw,n,nw,quad,s,si,(e one oneM s (af.output_mem_of_pairMember os)).mp os,?_⟩
    rcases tag with h|⟨δ,C,B,L,z,E,T,packet,i',iw',j',jw',hi,hj,u,v,iu,jv,atom⟩
    · exact .inl h
    · obtain ⟨ir,jr⟩:=nat_quad_indices_below Z hw tw iw jw nw rw kr quad
      exact .inr ⟨δ,C,B,L,z,E,T,packet,i',iw',j',jw',hi,hj,u,v,
        (e i' (bound i i' ir hi) u (af.output_mem_of_pairMember iu)).mp iu,
        (e j' (bound j j' jr hj) v (af.output_mem_of_pairMember jv)).mp jv,atom⟩
  exact ⟨transfer p q pf eq,transfer q p qf (fun i im a aQ=>(eq i im a aQ).symm)⟩

include Z in
/-- One actual continuous map on the entire original ordinal play space.
It depends on the selected packet, but its output always codes local tail
indices through the same global audit, not a separately chosen payoff. -/
theorem vp_menu_audit_map {w R Q U I F one tc tb tz teq tl te tt ti tv o u:M.Domain}
    (real:Baire_d J w R)(onew:M.mem one w)(ow:M.mem o w)(uw:M.mem u w)
    (runs:M.IsFunctionSpace J U w Q):
    ∃π,M.IsSetFunctionFromTo J π U R∧OrdContinuous (D:=M) w Q U R π∧
       ∀p c,Rd_entry_d p c π→VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u p c:=by
  obtainₛ (point) π,pf,pr:=⟪p∈U ↦ c∈R | c∈R∧VpMenuAudit(w,I,F,one,tc,tb,tz,teq,tl,te,tt,ti,tv,o,u,p,c)⟫ using J
  case total =>
    intro p pu
    exact vp_menu_audit_exists Z real ow uw
  case unique=>
    intro p pu c d ⟨cr,h⟩ ⟨dr,g⟩
    exact vp_menu_audit_unique Z real cr dr h g
  refine ⟨π,pf,?_,fun p c ent=>((pr p c).mp ent).2.2⟩
  intro p pu n nw
  obtain ⟨m,mw,om,bound⟩:=vp_menu_prefix_bound Z real.1 nw onew
  refine ⟨m,mw,?_⟩
  intro q qu eq c cr d dr pc qd k kn a aw
  have h:=((pr p c).mp pc).2.2
  have g:=((pr q d).mp qd).2.2
  have kw:=(real.1.isOrdinal K).transitive n nw k kn
  have sameAt:=vp_menu_audit_prefix_at Z real.1 ((runs p).mp pu) ((runs q).mp qu) nw kn om bound eq
    (I:=I) (F:=F) (tc:=tc) (tb:=tb) (tz:=tz) (teq:=teq) (tl:=tl) (te:=te) (tt:=tt) (ti:=ti) (tv:=tv)
  exact (h k kw a aw).trans ((or_congr (and_congr_right fun _=>sameAt)
    (and_congr_right fun _=>not_congr sameAt)).trans ((g k kw a aw).symm))

#print axioms vp_menu_prefix_bound
#print axioms vp_menu_audit_prefix_at
#print axioms vp_menu_audit_map
end UltimateL.RouteCol
