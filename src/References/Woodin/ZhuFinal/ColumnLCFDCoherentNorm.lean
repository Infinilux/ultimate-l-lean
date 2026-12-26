import ColumnLCFDInterval
import UltimateL_WoodinGHRealSplit
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (C:M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_predicate LCCoherentRead / lcCoherentRead_m (w R A H r b) in M using Z,I,Z.1 :=
  ⟪r∈R∧∃q∈R,∃y∈R,GhSplit(w,r,q,y)∧
    ∃i e c U G,LCStampedFirst(H,i,q)∧LCInterval(H,i,b)∧
      LCAt(H,i,e,c,U)∧rd_entry0_sat_l(e,G,A)∧rd_entry0_sat_l(y,b,G)⟫

include C in
theorem stamped_first_index_unique {H a i j r:M.Domain}
    (oa:M.IsOrdinal a) (ia:M.mem i a) (ja:M.mem j a)
    (l:LCStampedFirst (M:=M) H i r) (r':LCStampedFirst (M:=M) H j r):i=j:=by
  rcases oa.wellOrder.linear.compare i ia j ja with eq|ij|ji
  · exact Z.1.eq_of_same_members _ _ eq
  · obtain ⟨e,c,U,h,ru⟩:=l.1
    exact (r'.2 i ij e c U h ru).elim
  · obtain ⟨e,c,U,h,ru⟩:=r'.1
    exact (l.2 j ji e c U h ru).elim

structure CoherentContext (θ R P H a κ A : M.Domain) : Prop where
  oθ : M.IsOrdinal θ
  kθ : M.mem κ θ
  oa : M.IsOrdinal a
  space : ∀t,M.mem t P↔∃e c U,M.mem e θ∧M.mem c θ∧M.MemberSubset U R∧LCRecord (M:=M) t e c U
  hf : M.IsSetFunctionFromTo I H a P
  clock : LCClockLeast (M:=M) H κ
  first : ∀i,M.mem i a→∃r,M.mem r R∧LCStampedFirst (M:=M) H i r
  af : M.IsSetFunction I A
  ad : M.IsDomainOf I θ A
  rows : ∀e G,Rd_entry_d e G A→(∃b,M.mem b e)→
    M.IsSetFunctionFromTo I G R e∧M.IsSetSurjectiveOnto I G R e

include C in
theorem coherent_read_bound {θ R P H a κ A w r b:M.Domain}
    (ctx:CoherentContext C θ R P H a κ A)
    (h:LCCoherentRead C w R A H r b) : M.mem r R∧M.mem b κ :=by
  obtain ⟨rr,q,qr,y,yr,split,i,e,c,U,G,first,inter,at',eg,yb⟩:=h
  obtain ⟨e',c',U',at'',be⟩:=inter.1
  obtain ⟨rfl,_,_⟩:=stamped_at_unique C ctx.hf.1 at' at''
  obtain ⟨t,it,tr⟩:=at'
  exact ⟨rr,ctx.clock.1 i e ⟨t,c,U,it,tr⟩ b be⟩

include C in
theorem coherent_read_unique {θ R P H a κ A w r b b':M.Domain}
    (ctx:CoherentContext C θ R P H a κ A) (real:Baire_d I w R)
    (l:LCCoherentRead C w R A H r b) (r':LCCoherentRead C w R A H r b') : b=b':=by
  obtain ⟨rr,q,qr,y,yr,split,i,e,c,U,G,first,inter,at',eg,yb⟩:=l
  obtain ⟨_,q',_,y',_,split',j,e',c',U',G',first',inter',at'',eg',yb'⟩:=r'
  obtain ⟨rfl,rfl⟩:=gh_split_eq Z real.1 split split'
  have ia:M.mem i a:=by
    obtain ⟨t,it,_⟩:=at'
    exact ctx.hf.input_mem_of_pairMember it
  have ja:M.mem j a:=by
    obtain ⟨t,jt,_⟩:=at''
    exact ctx.hf.input_mem_of_pairMember jt
  obtain rfl:=stamped_first_index_unique C ctx.oa ia ja first first'
  obtain ⟨rfl,_,_⟩:=stamped_at_unique C ctx.hf.1 at' at''
  obtain rfl:=ctx.af.2 e G G' eg eg'
  obtain ⟨f,d,V,hit,bf⟩:=inter.1
  obtain ⟨rfl,_,_⟩:=stamped_at_unique C ctx.hf.1 at' hit
  exact (ctx.rows e G eg ⟨b,bf⟩).1.1.2 y b b' yb yb'

theorem coherent_read_onto {θ R P H a κ A w b:M.Domain}
    (ctx:CoherentContext C θ R P H a κ A) (real:Baire_d I w R)
    (bk:M.mem b κ):∃r,M.mem r R∧LCCoherentRead C w R A H r b:=by
  obtain ⟨i,ia,inter⟩:=interval_owner C ctx.oθ ctx.kθ ctx.oa ctx.space ctx.hf ctx.clock bk
  obtain ⟨q,qr,first⟩:=ctx.first i ia
  obtain ⟨e,c,U,at',be⟩:=inter.1
  obtain ⟨t,it,tr⟩:=at'
  obtain ⟨e',c',U',eθ,_,_,record⟩:=(ctx.space t).mp (ctx.hf.output_mem_of_pairMember it)
  obtain ⟨rfl,_,_⟩:=record_unique C tr record
  obtain ⟨G,eg⟩:=(ctx.ad e).mp eθ
  obtain ⟨y,yr,yb⟩:=(ctx.rows e G eg ⟨b,be⟩).2 b be
  obtain ⟨r,rr,split⟩:=gh_split_pair Z real qr yr
  exact ⟨r,rr,⟨rr,q,qr,y,yr,split,i,e,c,U,G,first,inter,⟨t,it,tr⟩,eg,yb⟩⟩

theorem coherent_norm_graph {θ R P H a κ A w:M.Domain}
    (ctx:CoherentContext C θ R P H a κ A) (real:Baire_d I w R) :
    ∃N D,M.IsSetFunctionFromTo I N D κ∧M.MemberSubset D R∧
      M.IsSetSurjectiveOnto I N D κ∧
      ∀r b,Rd_entry_d r b N↔LCCoherentRead C w R A H r b :=by
  obtainₛ D,dr:=⟪r∈R | ∃b,LCCoherentRead(w,R,A,H,r,b)⟫
  obtainₛ (point) N,nf,nr:=⟪r∈D ↦ b∈κ | LCCoherentRead(w,R,A,H,r,b)⟫ using I
  case unique =>
    intro r rd b b' hb hb'
    exact coherent_read_unique C ctx real hb hb'
  case bound =>
    intro r rd b h
    exact (coherent_read_bound C ctx h).2
  have exactRead r b:Rd_entry_d r b N↔LCCoherentRead C w R A H r b:=
    ⟨fun h=>((nr r b).mp h).2,fun h=>(nr r b).mpr ⟨(dr r).mpr ⟨(coherent_read_bound C ctx h).1,b,h⟩,h⟩⟩
  refine ⟨N,D,nf,fun r rd=>((dr r).mp rd).1,?_,exactRead⟩
  intro b bk
  obtain ⟨r,rr,h⟩:=coherent_read_onto C ctx real bk
  exact ⟨r,(dr r).mpr ⟨rr,b,h⟩,(exactRead r b).mpr h⟩

#print axioms coherent_read_onto
#print axioms coherent_norm_graph
end UltimateL.RouteCol.LCFD
