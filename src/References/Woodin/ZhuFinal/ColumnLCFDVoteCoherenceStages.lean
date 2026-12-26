import ColumnLCFDVotePrefix
import ColumnLCFDOrdinalSigns
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 5500000
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

/-- Coherence uses one actual cross-code diagram; independent
finite-dimensional ultrafilter choices would not establish it. -/
theorem vote_coherence_stages {c f g F G n m a b v A Y V U:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (fr:(hb_model_l Z q).mem f E.base.B) (gr:(hb_model_l Z q).mem g E.base.B)
    (rf:LCTupleRank C E.base.D c f F) (rg:LCTupleRank C E.base.D c g G)
    (nw:(hb_model_l Z q).mem n E.base.v) (mw:(hb_model_l Z q).mem m E.base.v)
    (vf:Fn0_d m n v) (_na:Fn0_d n c a) (nb:Cp0_d m n c v a b)
    (af:(hb_model_l Z q).MemberSubset a F) (bg:(hb_model_l Z q).MemberSubset b G)
    (yr:Es_pull_d m n E.base.T.κ v A Y)
    (vr:LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f Y V)
    (ur:LCVoteSet C E.base.D E.base.T.H E.base.T.len m E.base.T.κ g A U):
    ∃B,StrongStageLarge Z E.base c B∧∀j,(hb_model_l Z q).mem j B→
      ((hb_model_l Z q).mem j V↔(hb_model_l Z q).mem j U):=by
  obtain ⟨B,bl,read⟩:=strong_tuple_compare_large Z E ct fr gr rf rg
  refine ⟨B,bl,?_⟩
  intro j jb
  have jj:=bl.1 j jb
  obtain ⟨s⟩:=E.base.T.stage j jj
  obtain ⟨F',G',rf',rg',cmp⟩:=read j jb s
  obtain ⟨a',af',asub,ar'⟩:=vote_prefix_exists Z E nw s.cκ rf'
  obtain ⟨b',bf',bsub,br'⟩:=vote_prefix_exists Z E mw s.cκ rg'
  have push {i α:(hb_model_l Z q).Domain} (ia:Rd_entry_d i α a):Rd_entry_d i α F:=by
    obtain ⟨v,vp,va⟩:=ia;exact ⟨v,vp,af v va⟩
  have push' {i α:(hb_model_l Z q).Domain} (ia:Rd_entry_d i α b):Rd_entry_d i α G:=by
    obtain ⟨v,vp,va⟩:=ia;exact ⟨v,vp,bg v va⟩
  have cp:Cp0_d m n E.base.T.κ v a' b':=by
    refine ⟨bf',?_⟩
    intro i im
    obtain ⟨r,rn,α,_,ir,ra,ia⟩:=nb.2 i im
    obtain ⟨α',ακ,ra'⟩:=af'.2.1 r rn
    obtain ⟨β',_,ib'⟩:=bf'.2.1 i im
    have rw: (hb_model_l Z q).mem r E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive n nw r rn
    have iw: (hb_model_l Z q).mem i E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive m mw i im
    have eq:=((cmp r rw i iw α α α' β' (push ra) (push' ia)
      ((ar' r rn α').mp ra') ((br' i im β').mp ib')).1).mp rfl
    exact ⟨r,rn,α',ακ,ir,ra',eq.symm ▸ ib'⟩
  have iff0: (hb_model_l Z q).mem a' Y↔(hb_model_l Z q).mem b' A:=by
    refine (yr a').trans ⟨?_,fun h=>⟨af',b',h,cp⟩⟩
    rintro ⟨_,t,ta,ct'⟩
    exact (cp0_unique_l W.1 vf af' ct' cp) ▸ ta
  exact (vote_prefix_read Z E jj s rf' af' asub vr).trans
    (iff0.trans (vote_prefix_read Z E jj s rg' bf' bsub ur).symm)

theorem vote_coherent_large {c B V U P Q:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (bl:StrongStageLarge Z E.base c B)
    (cmp:∀i,(hb_model_l Z q).mem i B→((hb_model_l Z q).mem i V↔(hb_model_l Z q).mem i U))
    (vs:(hb_model_l Z q).MemberSubset V E.base.T.len) (us:(hb_model_l Z q).MemberSubset U E.base.T.len)
    (vp:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len V P)
    (up:LCGXPayoff W E.base.v E.base.B E.base.Ar E.base.J E.base.T.Q E.base.T.H c E.base.T.len U Q)
    (vd:Det_d I0 E.base.v E.base.B E.base.Tfin P) (ud:Det_d I0 E.base.v E.base.B E.base.Tfin Q):
    StrongStageLarge Z E.base c V↔StrongStageLarge Z E.base c U:=by
  have hZF : (hb_model_l Z q).Models ZF := W
  have hKP := ZF.modelsKP hZF
  obtainₛ Vc,vc:=⟪i∈E.base.T.len | i∉V⟫
  obtainₛ Uc,uc:=⟪i∈E.base.T.len | i∉U⟫
  constructor
  · intro vl
    rcases gx_determined_large C (z:=E.base.z) (o:=E.base.o) us uc up ud with l|l
    · exact l
    · obtain ⟨i,_,ib,iv,iu⟩:=source_claim_three Z E.base ct B V Uc bl vl l
      exact (((uc i).mp iu).2 ((cmp i ib).mp iv)).elim
  · intro ul
    rcases gx_determined_large C (z:=E.base.z) (o:=E.base.o) vs vc vp vd with l|l
    · exact l
    · obtain ⟨i,_,ib,iu,iv⟩:=source_claim_three Z E.base ct B U Vc bl ul l
      exact (((vc i).mp iv).2 ((cmp i ib).mpr iu)).elim

end
#print axioms vote_coherence_stages
#print axioms vote_coherent_large
end UltimateL.RouteCol.LCFD
