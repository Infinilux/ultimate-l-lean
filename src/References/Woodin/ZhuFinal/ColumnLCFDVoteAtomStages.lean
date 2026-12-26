import ColumnLCFDVotePrefix
import ColumnLCFDOrdinalSigns
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 4500000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem vote_atom_stages (eq:Bool) {c f F n a i r α β Y V:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rf:LCTupleRank C E.base.D c f F) (nw:(hb_model_l Z q).mem n E.base.v)
    (na:Fn0_d n c a) (af:(hb_model_l Z q).MemberSubset a F) (ia:Rd_entry_d i α a) (rb:Rd_entry_d r β a)
    (yr:∀b,(hb_model_l Z q).mem b Y↔Fn0_d n E.base.T.κ b∧Ea_test_d eq E.base.T.κ i r b)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f Y V):
    ∃B,StrongStageLarge Z E.base c B∧∀j,(hb_model_l Z q).mem j B→
      ((hb_model_l Z q).mem j V↔if eq then α=β else (hb_model_l Z q).mem α β):=by
  obtain ⟨B,bl,read⟩:=strong_tuple_compare_large Z E ct fr fr rf rf
  refine ⟨B,bl,?_⟩
  intro j jb
  have jj:=bl.1 j jb
  obtain ⟨s⟩:=E.base.T.stage j jj
  obtain ⟨F',G',rf',rg',cmp⟩:=read j jb s
  have eq':G'=F':=strong_tuple_unique Z E rg' rf'
  subst G'
  obtain ⟨b,bf,sub,br⟩:=vote_prefix_exists Z E nw s.cκ rf'
  have in':(hb_model_l Z q).mem i n:=(na.bound_l ia).1
  have rn:(hb_model_l Z q).mem r n:=(na.bound_l rb).1
  have iw: (hb_model_l Z q).mem i E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw i in'
  have rw: (hb_model_l Z q).mem r E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw r rn
  obtain ⟨α',_,ia'⟩:=bf.2.1 i in'
  obtain ⟨β',_,rb'⟩:=bf.2.1 r rn
  have push {i α:(hb_model_l Z q).Domain} (ia:Rd_entry_d i α a):Rd_entry_d i α F:=by
    obtain ⟨v,vp,va⟩:=ia;exact ⟨v,vp,af v va⟩
  have sign:=cmp i iw r rw α β α' β' (push ia) (push rb) ((br i in' α').mp ia') ((br r rn β').mp rb')
  have iff0: (if eq then α=β else (hb_model_l Z q).mem α β)↔(if eq then α'=β' else (hb_model_l Z q).mem α' β'):=by
    cases eq
    · exact sign.2
    · exact sign.1
  have yp:(hb_model_l Z q).mem b Y↔Ea_test_d eq E.base.T.κ i r b:=
    (yr b).trans ⟨fun h=>h.2,fun h=>⟨bf,h⟩⟩
  exact (vote_prefix_read Z E jj s rf' bf sub vr).trans
    (yp.trans ((ea_test_read_l eq bf ia' rb').trans iff0.symm))

theorem vote_atom_large (eq:Bool) {c f F n a i r α β Y V Pay:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B)
    (rf:LCTupleRank C E.base.D c f F) (nw:(hb_model_l Z q).mem n E.base.v)
    (na:Fn0_d n c a) (af:(hb_model_l Z q).MemberSubset a F) (ia:Rd_entry_d i α a) (rb:Rd_entry_d r β a)
    (yr:∀b,(hb_model_l Z q).mem b Y↔Fn0_d n E.base.T.κ b∧Ea_test_d eq E.base.T.κ i r b)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f Y V)
    (pay:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len V Pay)
    (det:Det_d I0 E.base.v E.base.B E.base.Tfin Pay):
    StrongStageLarge Z E.base c V↔if eq then α=β else (hb_model_l Z q).mem α β:=by
  obtain ⟨B,bl,br⟩:=vote_atom_stages Z E eq ct fr rf nw na af ia rb yr vr
  refine ⟨?_,?_⟩
  · intro vl
    obtain ⟨j,_,jb,jv,_⟩:=source_claim_three Z E.base ct B V V bl vl vl
    exact (br j jb).mp jv
  · intro yes
    exact gx_large_superset C (source_claim_three Z E.base ct) bl (fun j jb=>(br j jb).mpr yes)
      (fun j jv=>((vr j).mp jv).1) pay det

end
#print axioms vote_atom_stages
#print axioms vote_atom_large
end UltimateL.RouteCol.LCFD
