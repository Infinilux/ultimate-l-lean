import ColumnLCFDVote
import ColumnLCFDTupleCompareLarge
import ColumnLCFDStrongSourceReaders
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

/-- Any two valid tuple names extending the same actual finite support
give identical reflected support on a GX-large set. The proof uses the
actual cross-coordinate comparison from the one stopped run. -/
theorem vote_same_support_large {c f g F G n a:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B) (gr:(hb_model_l Z q).mem g E.base.B)
    (rf:LCTupleRank C E.base.D c f F) (rg:LCTupleRank C E.base.D c g G)
    (nw:(hb_model_l Z q).mem n E.base.v) (na:Fn0_d n c a)
    (af:(hb_model_l Z q).MemberSubset a F) (ag:(hb_model_l Z q).MemberSubset a G):
    ∃B,StrongStageLarge Z src c B∧∀j,(hb_model_l Z q).mem j B→
      ∀s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j,
      ∃ F' G',LCTupleRank C E.base.D s.c f F'∧LCTupleRank C E.base.D s.c g G'∧
      ∀b,Fn0_d n E.base.T.κ b→((hb_model_l Z q).MemberSubset b F'↔(hb_model_l Z q).MemberSubset b G'):=by
  obtain ⟨B,bl,read⟩:=strong_tuple_compare_large Z E ct fr gr rf rg
  refine ⟨B,bl,?_⟩
  intro j jb s
  obtain ⟨F',G',rF',rG',cmp⟩:=read j jb s
  refine ⟨F',G',rF',rG',?_⟩
  intro b bf
  have top:=fn0_function_l (ZF.modelsKP W) na
  have iw i (hi:(hb_model_l Z q).mem i n):(hb_model_l Z q).mem i E.base.v:=
    (E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw i hi
  have localEq i (hi:(hb_model_l Z q).mem i n) α' β' (ia':Rd_entry_d i α' F') (ib':Rd_entry_d i β' G') : α'=β':=by
    obtain ⟨α,_,r,pr,ra⟩:=top.2.2 i hi
    exact ((cmp i (iw i hi) i (iw i hi) α α α' β' ⟨r,pr,af r ra⟩ ⟨r,pr,ag r ra⟩ ia' ib').1).mp rfl
  have ff:=strong_tuple_type Z E rF'
  have gf:=strong_tuple_type Z E rG'
  constructor
  · intro sub r rb
    obtain ⟨i,hi,α,_,pr⟩:=bf.1 r rb
    obtain ⟨β,_,r',pr',rr⟩:=gf.2.2 i (iw i hi)
    have eq:=localEq i hi α β ⟨r,pr,sub r rb⟩ ⟨r',pr',rr⟩
    exact (kpair_unique_l L W.1 (eq ▸ pr) pr').symm ▸ rr
  · intro sub r rb
    obtain ⟨i,hi,β,_,pr⟩:=bf.1 r rb
    obtain ⟨α,_,r',pr',rr⟩:=ff.2.2 i (iw i hi)
    have eq:=localEq i hi α β ⟨r',pr',rr⟩ ⟨r,pr,sub r rb⟩
    exact (kpair_unique_l L W.1 (eq ▸ pr') pr) ▸ rr

/-- The existential vote and the vote using a single chosen code agree
provided that code's vote game is determined. Crucially the arbitrary
alternative code need not be good, and its game need not be decided. -/
theorem vote_selected_iff {c f F n a Y V Pay:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rf:LCTupleRank C E.base.D c f F) (nw:(hb_model_l Z q).mem n E.base.v) (na:Fn0_d n c a)
    (af:(hb_model_l Z q).MemberSubset a F)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f Y V)
    (pay:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len V Pay)
    (det:Det_d I0 E.base.v E.base.B E.base.Tfin Pay):
    LCVote C E.base.D E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len E.base.Tfin E.base.z E.base.o E.base.T.κ a Y↔
      StrongStageLarge Z src c V:=by
  refine ⟨?_,fun l=>(vote_read C na nw).mpr ⟨f,F,V,fr,rf,af,vr,l⟩⟩
  intro vo
  obtain ⟨g,G,V',gr,rg,ag,v'r,v'l⟩:=(vote_read C na nw).mp vo
  have hZF : (hb_model_l Z q).Models ZF := W
  have hKP := ZF.modelsKP hZF
  obtainₛ Vc,vc:=⟪j∈E.base.T.len | j∉V⟫
  rcases gx_determined_large C (z:=E.base.z) (o:=E.base.o) (fun i h=>((vr i).mp h).1) vc pay det with l|lc
  · exact l
  · obtain ⟨B,bl,read⟩:=vote_same_support_large Z E ct fr gr rf rg nw na af ag
    obtain ⟨i,ii,ib,iv',ivc⟩:=source_claim_three Z src ct B V' Vc bl v'l lc
    obtain ⟨s⟩:=E.base.T.stage i ii
    obtain ⟨G',rG',b,by',bf,sub⟩:=(vote_set_stage_read C E.base.T ii s v'r).mp iv'
    obtain ⟨F',G'',rF',rG'',cmp⟩:=read i ib s
    obtain rfl:=strong_tuple_unique Z E rG'' rG'
    have hsub: (hb_model_l Z q).MemberSubset b F':=(cmp b bf).mpr sub
    exact (((vc i).mp ivc).2 ((vote_set_stage_read C E.base.T ii s vr).mpr ⟨F',rF',b,by',bf,hsub⟩)).elim

#print axioms vote_same_support_large
#print axioms vote_selected_iff
end
end UltimateL.RouteCol.LCFD
