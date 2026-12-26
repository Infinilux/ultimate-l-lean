import ColumnLCFDTupleDiagram
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 3500000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)
local notation "src" => E.base

theorem strong_tuple_unique {c code F G:(hb_model_l Z q).Domain}
    (l:LCTupleRank C E.base.D c code F) (r:LCTupleRank C E.base.D c code G):F=G:=
  tuple_rank_unique C E.base.real E.base.af E.base.rows E.base.pad E.base.packet E.base.arith E.base.md E.base.prod E.base.inj
    E.base.finite E.base.topSub E.base.topNonempty E.base.ne l r

theorem strong_tuple_type {c code F:(hb_model_l Z q).Domain}
    (l:LCTupleRank C E.base.D c code F):(hb_model_l Z q).IsSetFunctionFromTo I0 F E.base.v c:=by
  obtain ⟨D0,ext,w',R,θ,A,P,a,b,t,u,extra,Ar,J,idx,z,o,Top,T,Qf,Jf,N,G,tag,_,f,_,pad,pkt,arith,md,ct,cr,sp,cn,sc,ff,rd⟩:=l
  obtain ⟨rfl,rfl⟩:=(I0).injective E.base.pad pad
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩:=program_packet_unique C E.base.packet pkt
  exact ff

/-- Simultaneous cross-code order agreement at a genuine GX-large
    set of stages, for arbitrary two countable ordinal lists. -/
theorem strong_tuple_compare_large {c f g F G:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B) (gr:(hb_model_l Z q).mem g E.base.B)
    (l:LCTupleRank C E.base.D c f F) (r:LCTupleRank C E.base.D c g G):
    ∃B,StrongStageLarge Z src c B∧∀j,(hb_model_l Z q).mem j B→
      ∀s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j,
      ∃F' G',LCTupleRank C E.base.D s.c f F'∧LCTupleRank C E.base.D s.c g G'∧
        ∀i,(hb_model_l Z q).mem i E.base.v→∀j,(hb_model_l Z q).mem j E.base.v→∀α β α' β',
        Rd_entry_d i α F→Rd_entry_d j β G→Rd_entry_d i α' F'→Rd_entry_d j β' G'→
        (α=β↔α'=β')∧((hb_model_l Z q).mem α β↔(hb_model_l Z q).mem α' β'):=by
  have ff:=strong_tuple_type Z E l
  have gf:=strong_tuple_type Z E r
  obtain ⟨eq,lt,er,lr,diag⟩:=tuple_diagram_exists C E.base.real E.base.prod E.base.inj E.base.zw E.base.ow E.base.ne ff gf
  obtain ⟨s,sr,s2⟩:=gh_split_pair W E.base.real er lr
  obtain ⟨r0,rr,s1⟩:=gh_split_pair W E.base.real gr sr
  obtain ⟨v,vr,s0⟩:=gh_split_pair W E.base.real fr rr
  have rd H c':Formula.satisfies (⟨fun i=>[v,H,c',E.Dhat].get i,fun _=>E.Dhat⟩:Env L 4) tuple_compare_formula↔
      ∃F G,LCTupleRank C E.base.D c' f F∧LCTupleRank C E.base.D c' g G∧LCTupleDiagram (M:=L) E.base.v E.base.Ar E.base.J E.base.z F G eq lt:=
    tuple_compare_read C E.base.real E.pad E.base.pad E.base.packet E.base.arith fr gr er lr rr sr s0 s1 s2
  obtain ⟨B,bl,read⟩:=gx_installed_query C E.base.T E.base.real E.base.prod E.base.inj ct vr E.base.finite tuple_compare_formula
    (E.extraNormals tuple_compare_formula tuple_compare_closed (by simp [lcfd_extender_tests])) ((rd E.base.T.H c).mpr ⟨F,G,l,r,diag⟩)
  refine ⟨B,bl,?_⟩
  intro j jb t
  obtain ⟨F',G',l',r',diag'⟩:=(rd t.pre t.c).mp (read j jb t)
  exact ⟨F',G',l',r',fun i iw j jw α β α' β' ia jb ia' jb'=>tuple_diagram_compare C E.base.prod E.base.inj iw jw diag diag' ia jb ia' jb'⟩
end
#print axioms strong_tuple_type
#print axioms strong_tuple_unique
#print axioms strong_tuple_compare_large
end UltimateL.RouteCol.LCFD
