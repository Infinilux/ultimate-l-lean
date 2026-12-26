import ColumnLCFDSourceVoteSets
import ColumnLCFDTupleCompareLarge
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)
theorem source_vote_prefix_unique {n F b b':(hb_model_l Z q).Domain}
    (ff:(hb_model_l Z q).IsSetFunction I0 F) (bf:Fn0_d n E.base.T.κ b) (bf':Fn0_d n E.base.T.κ b')
    (bs:(hb_model_l Z q).MemberSubset b F) (bs':(hb_model_l Z q).MemberSubset b' F):b=b':=by
  apply bf.ext_l W.1 bf'
  intro i in'
  obtain ⟨a,_,ia⟩:=bf.2.1 i in'
  obtain ⟨a',_,ia'⟩:=bf'.2.1 i in'
  have toF {j α b} (r:Rd_entry_d j α b) (sub:(hb_model_l Z q).MemberSubset b F):Rd_entry_d j α F:=by
    obtain ⟨u,up,ub⟩:=r
    exact ⟨u,up,sub u ub⟩
  obtain rfl:=ff.2 i a a' (toF ia bs) (toF ia' bs')
  exact ⟨a,ia,ia'⟩
set_option maxHeartbeats 8000000 in
/-- 5.29(1a) common witness for a genuine old indexed family of
fixed-row votes, at every length γ<κ. The vote-set family is OD
from the single selected good tuple and the old family, hence
the old ranked common-point lemma applies in the SAME run. -/
theorem source_vote_ranked_fip {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c n f γ Y:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c E.base.θ) (nw:(hb_model_l Z q).mem n E.base.v)
    (γκ:(hb_model_l Z q).mem γ E.base.T.κ)
    (yf:(hb_model_l Z q).IsSetFunction I0 Y) (yd:(hb_model_l Z q).IsDomainOf I0 γ Y)
    (fo:Ob_d p' f.val) (Yo:Ob_d p' Y.val)
    (base:∃b,Fn0_d n E.base.T.κ b)
    (votes:∀i A,(hb_model_l Z q).mem i γ→Rd_entry_d i A Y→
      ∃V,LCVoteSet C E.base.D E.base.T.H E.base.T.len n E.base.T.κ f A V∧StrongStageLarge Z E.base c V):
    ∃b,Fn0_d n E.base.T.κ b∧∀i A,(hb_model_l Z q).mem i γ→Rd_entry_d i A Y→(hb_model_l Z q).mem b A:=by
  by_cases ne:∃j,(hb_model_l Z q).mem j γ
  · obtain ⟨j,jγ⟩:=ne
    obtain ⟨V,vr,vf,vd⟩:=vote_sets_exists C (D:=E.base.D) (H:=E.base.T.H) (len:=E.base.T.len) (n:=n) (κ:=E.base.T.κ) (f:=f) yf yd
    have vo:=source_vote_sets_od Z E.base real ord xr deg pair so do' old nw fo ((E.base.hart.1.mem E.base.T.kθ).mem γκ) Yo vr
    have vl i U (ig:(hb_model_l Z q).mem i γ) (iu:Rd_entry_d i U V):StrongStageLarge Z E.base c U:=by
      obtain ⟨_,A,ia,r⟩:=(vr.2 i U).mp iu
      obtain ⟨U',r',l⟩:=votes i A ig ia
      exact source_vote_set_unique Z E.base r' r ▸ l
    obtain ⟨i,ii,all⟩:=source_gx_ranked_intersection Z E.base real ord xr deg pair so do' old good space ct γκ vf (fun j jg=>(vd j).mp jg) vl vo
    obtain ⟨s⟩:=E.base.T.stage i ii
    obtain ⟨U,ju⟩:=(vd j).mp jγ
    obtain ⟨_,A,ja,r⟩:=(vr.2 j U).mp ju
    obtain ⟨F,rf,b,ba,bf,bs⟩:=(vote_set_stage_read C E.base.T ii s r).mp (all j U jγ ju)
    refine ⟨b,bf,?_⟩
    intro k B kγ kb
    obtain ⟨U',ku⟩:=(vd k).mp kγ
    obtain ⟨_,B',kb',r'⟩:=(vr.2 k U').mp ku
    obtain rfl:=yf.2 k B B' kb kb'
    obtain ⟨b',b'B,bf',bs'⟩:=(source_vote_present Z E.base ii s rf r').mp (all k U' kγ ku)
    have eq:=source_vote_prefix_unique Z E (strong_tuple_type Z E rf).1 bf bf' bs bs'
    exact eq.symm ▸ b'B
  · obtain ⟨b,bf⟩:=base
    exact ⟨b,bf,fun i _ ig _=>(ne ⟨i,ig⟩).elim⟩
end
#print axioms source_vote_ranked_fip
end UltimateL.RouteCol.LCFD


