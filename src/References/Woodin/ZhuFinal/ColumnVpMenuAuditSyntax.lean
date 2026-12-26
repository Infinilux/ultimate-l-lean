import ColumnVpAuditMatches
import ColumnZhuCanonicalFamily
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
open UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

/-- Tail coordinates in the original whole play are shifted by exactly two
internal natural successors. No external standardness is used. -/
set_predicate VpShift2 / vpShift2_m (i j) in M :=
  ⟪∃ a,KP.succ0_sat_l(a,i) ∧ KP.succ0_sat_l(j,a)⟫

omit Z in
theorem vp_shift2_exists {w i:M.Domain}(hw:M.IsOmega w)(iw:M.mem i w):
    ∃j,M.mem j w∧VpShift2 i j:=by
  obtain ⟨a,sa,aw⟩:=hw.1.2 i iw
  obtain ⟨j,sj,jw⟩:=hw.1.2 a aw
  exact ⟨j,jw,a,sa,sj⟩

include Z in
theorem vp_shift2_unique {i j j':M.Domain}(h:VpShift2 i j)(h':VpShift2 i j'):j=j':=by
  obtain ⟨a,sa,sj⟩:=h
  obtain ⟨a',sa',sj'⟩:=h'
  have eq:=Z.1.eq_of_same_members a a' (fun x=>(sa x).trans (sa' x).symm)
  subst a'
  exact Z.1.eq_of_same_members j j' (fun x=>(sj x).trans (sj' x).symm)

include Z in
private theorem vp_succ_lt {i j i' j':M.Domain}(oi:M.IsOrdinal i)(oj:M.IsOrdinal j)
    (ij:M.mem i j)(si:M.SuccessorOf i' i)(sj:M.SuccessorOf j' j):M.mem i' j':=by
  have oi':=KP.successor_isOrdinal K oi si
  have sub:M.MemberSubset i' j:=fun x xi=>((si x).mp xi).elim (oj.transitive i ij x) (fun e=>(Z.1.eq_of_same_members x i e).symm▸ij)
  rcases KP.ordinal_trichotomy_l K oi' oj with eq|lt|gt
  · exact (sj i').mpr (.inr (eq▸fun _=>Iff.rfl))
  · exact (sj i').mpr (.inl lt)
  · exact (KP.mem_irrefl_d K j (sub j gt)).elim

include Z in
theorem vp_shift2_lt {w i j i' j':M.Domain}(hw:M.IsOmega w)(jw:M.mem j w)
    (ij:M.mem i j)(si:VpShift2 i i')(sj:VpShift2 j j'):M.mem i' j':=by
  obtain ⟨a,sa,sa'⟩:=si
  obtain ⟨b,sb,sb'⟩:=sj
  have oj:=(hw.isOrdinal K).mem jw
  have oi:=oj.mem ij
  exact vp_succ_lt Z (KP.successor_isOrdinal K oi sa) (KP.successor_isOrdinal K oj sb)
    (vp_succ_lt Z oi oj ij sa sb) sa' sb'

/-- The literal chosen row is a fixed (ordinal carrier, six-field packet)
from the one actual family graph. Indexed selection is deterministic. -/
set_predicate VpMenuPacket / vpMenuPacket_m (F s δ C B L z E T) in M :=
  ⟪∃ p t,rd_entry0_sat_l(s,p,F)∧kpair0_sat_l(p,δ,t)∧VpCodeTuple(t,C,B,L,z,E,T)⟫

include Z in
theorem vp_menu_packet_unique {F I V s δ C B L z E T δ' C' B' L' z' E' T':M.Domain}
    (ff:M.IsSetFunctionFromTo J F I V)(h:VpMenuPacket F s δ C B L z E T)
    (h':VpMenuPacket F s δ' C' B' L' z' E' T'):
    δ=δ'∧C=C'∧B=B'∧L=L'∧z=z'∧E=E'∧T=T':=by
  obtain ⟨p,t,sp,pt,tu⟩:=h
  obtain ⟨p',t',sp',pt',tu'⟩:=h'
  obtain rfl:=ff.1.2 s p' p sp' sp
  obtain ⟨rfl,rfl⟩:=J.injective pt pt'
  exact ⟨rfl,vp_tuple_decode_unique Z tu tu'⟩

/-- Old seven tags retain the exact old local checks. `ti` reads only that
selection is valid; `tv` checks that the actual tail digit lies in δ. -/
set_predicate VpMenuAuditAt / vpMenuAuditAt_m (w I F one tc tb tz teq tl te tt ti tv play k) in M using Z,J :=
  ⟪∃ t∈w,∃ i∈w,∃ j∈w,∃ n∈w,NatQuad(t,i,j,n,k) ∧
    ∃s∈I,rd_entry0_sat_l(one,s,play) ∧
      (t=ti ∨ ∃δ C B L z E T,VpMenuPacket(F,s,δ,C,B,L,z,E,T) ∧
        ∃i'∈w,∃j'∈w,VpShift2(i,i')∧VpShift2(j,j')∧
          ∃p q,rd_entry0_sat_l(i',p,play) ∧ rd_entry0_sat_l(j',q,play) ∧
            ((t=tv∧p∈δ)∨VpAuditAtom(C,B,L,z,E,T,tc,tb,tz,teq,tl,te,tt,t,p,q,j,n)))⟫

set_predicate VpMenuAudit / vpMenuAudit_m (w I F one tc tb tz teq tl te tt ti tv o u play c) in M using Z,J :=
  ⟪∀k∈w,∀a∈w,rd_entry0_sat_l(k,a,c) ↔
    (a=u∧VpMenuAuditAt(w,I,F,one,tc,tb,tz,teq,tl,te,tt,ti,tv,play,k))∨
    (a=o∧¬VpMenuAuditAt(w,I,F,one,tc,tb,tz,teq,tl,te,tt,ti,tv,play,k))⟫

include Z in
theorem vp_menu_audit_exists {w R I F one tc tb tz teq tl te tt ti tv o u play:M.Domain}
    (real:Baire_d J w R)(ow:M.mem o w)(uw:M.mem u w):
    ∃ c,M.mem c R∧VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c:=by
  obtainₛ (point) c,cf,cr:=⟪k∈w ↦ a∈w |
    a∈w∧((a=u∧VpMenuAuditAt(w,I,F,one,tc,tb,tz,teq,tl,te,tt,ti,tv,play,k))∨
      (a=o∧¬VpMenuAuditAt(w,I,F,one,tc,tb,tz,teq,tl,te,tt,ti,tv,play,k)))⟫ using J
  case total=>
    intro k kw
    by_cases h:VpMenuAuditAt Z w I F one tc tb tz teq tl te tt ti tv play k
    · exact ⟨u,uw,.inl ⟨rfl,h⟩⟩
    · exact ⟨o,ow,.inr ⟨rfl,h⟩⟩
  case unique=>
    intro k _ a b ⟨_,h⟩ ⟨_,g⟩
    rcases h with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rcases g with ⟨rfl,g⟩|⟨rfl,g⟩
    · rfl
    · exact (g h).elim
    · exact (h g).elim
    · rfl
  refine ⟨c,(real.2 c).mpr cf,?_⟩
  intro k kw a aw
  constructor
  · intro h
    rcases ((cr k a).mp h).2.2 with ⟨rfl,p⟩|⟨rfl,p⟩
    · exact .inl ⟨fun _=>Iff.rfl,p⟩
    · exact .inr ⟨fun _=>Iff.rfl,p⟩
  · intro h
    apply (cr k a).mpr
    refine ⟨kw,aw,?_⟩
    rcases h with ⟨h,p⟩|⟨h,p⟩
    · exact .inl ⟨Z.1.eq_of_same_members _ _ h,p⟩
    · exact .inr ⟨Z.1.eq_of_same_members _ _ h,p⟩

include Z in
theorem vp_menu_audit_unique {w R I F one tc tb tz teq tl te tt ti tv o u play c d:M.Domain}
    (real:Baire_d J w R)(cr:M.mem c R)(dr:M.mem d R)
    (h:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play c)
    (g:VpMenuAudit Z w I F one tc tb tz teq tl te tt ti tv o u play d):c=d:=by
  have cf:=(real.2 c).mp cr
  have df:=(real.2 d).mp dr
  apply cf.1.1.eq_of_pairMember_iff Z.1 df.1.1
  intro i a
  constructor
  · intro ia
    exact (g i (cf.input_mem_of_pairMember ia) a (cf.output_mem_of_pairMember ia)).mpr
      ((h i (cf.input_mem_of_pairMember ia) a (cf.output_mem_of_pairMember ia)).mp ia)
  · intro ia
    exact (h i (df.input_mem_of_pairMember ia) a (df.output_mem_of_pairMember ia)).mpr
      ((g i (df.input_mem_of_pairMember ia) a (df.output_mem_of_pairMember ia)).mp ia)

#print axioms vp_shift2_exists
#print axioms vp_shift2_unique
#print axioms vp_shift2_lt
#print axioms vp_menu_packet_unique
#print axioms vp_menu_audit_exists
#print axioms vp_menu_audit_unique
end UltimateL.RouteCol
