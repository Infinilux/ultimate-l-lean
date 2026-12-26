import ColumnLCFDVoteOldPrefix
import ColumnLCFDVoteFiberTree
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "N" => hb_model_l Z p
local notation "V" => hb_model_zf_l Z p
local notation "I0" => kp_pair_l (ZF.modelsKP W)
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests) {po:Ob_d q p} {c:(hb_model_l Z q).Domain}
variable (F:ActualVoteFamily Z E.base po c)
set_option maxHeartbeats 8000000 in
theorem vote_fixed_row_fip {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    (ct:(hb_model_l Z q).mem c E.base.θ)
    {n a U D γ Y:(hb_model_l Z p).Domain}
    (nw:(hb_model_l Z p).mem n F.w0) (na:Fn0_d n F.c0 a) (au:Rd_entry_d a U F.F)
    (Dread:∀b,(hb_model_l Z p).mem b D↔Fn0_d n F.k0 b)
    (Dne:∃b,(hb_model_l Z p).mem b D)
    {f A:(hb_model_l Z q).Domain}
    (fr:(hb_model_l Z q).mem f E.base.B) (rank:LCTupleRank C E.base.D c f A)
    (asub:(hb_model_l Z q).MemberSubset ((lcVoteHODMap Z po).map a) A) (fo:Ob_d p' f.val)
    (γκ:(hb_model_l Z p).mem γ F.k0)
    (yf:(hb_model_l Z p).IsSetFunctionFromTo IN Y γ U):
    ∃b,(hb_model_l Z p).mem b D∧∀i B,(hb_model_l Z p).mem i γ→Rd_entry_d i B Y→(hb_model_l Z p).mem b B:=by
  let j:=lcVoteHODMap Z po
  have nw':(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ (lcVoteHODMap Z po).mem.mpr nw
  have na':Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have γκ':(hb_model_l Z q).mem (j.map γ) E.base.T.κ:=F.kEq ▸ (lcVoteHODMap Z po).mem.mpr γκ
  have yf':(hb_model_l Z q).IsSetFunctionFromTo I0 (j.map Y) (j.map γ) (j.map U):=
    image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) j.map j.inj j.full yf
  have Yo:Ob_d p' (j.map Y).val:=ob_trans_l Z old (oa_bracket_l.mp (ha_oa_l Y.property))
  have votes i B (ig:(hb_model_l Z q).mem i (j.map γ)) (ib:Rd_entry_d i B (j.map Y)):
      ∃A0,LCVoteSet C E.base.D E.base.T.H E.base.T.len (j.map n) E.base.T.κ f B A0∧StrongStageLarge Z E.base c A0:=by
    obtain ⟨i0,ig0,rfl⟩:=(j.full γ i).mp ig
    obtain ⟨B0,bu0,rfl⟩:=(j.full U B).mp (yf'.output_mem_of_pairMember ib)
    have bvote:=((vote_old_row Z E.base F nw na au).mp bu0).2
    have bo:Ob_d p' (j.map B0).val:=ob_trans_l Z old (oa_bracket_l.mp (ha_oa_l B0.property))
    obtain ⟨U0,ur,_,eq⟩:=vote_good_read Z E real ord xr deg pair so do' old good space ct fr rank nw' na' asub fo bo
    exact ⟨U0,ur,eq.mp bvote⟩
  obtain ⟨b0,bD⟩:=Dne
  have base:∃b,Fn0_d (j.map n) E.base.T.κ b:=⟨j.map b0,F.kEq ▸ (vote_old_fn Z (po:=po)).mp ((Dread b0).mp bD)⟩
  obtain ⟨b,bf,all⟩:=source_vote_ranked_fip Z E real ord xr deg pair so do' old good space ct nw' γκ' yf'.1 yf'.2.1 fo Yo base votes
  obtain ⟨b1,be,bfn⟩:=vote_tuple_old Z E.base F nw bf
  refine ⟨b1,(Dread b1).mpr bfn,?_⟩
  intro i B ig ib
  have ib':Rd_entry_d (j.map i) (j.map B) (j.map Y):=
    (image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp ib
  exact j.mem.mp (be.symm ▸ all (j.map i) (j.map B) (j.mem.mpr ig) ib')
end
#print axioms vote_fixed_row_fip
end UltimateL.RouteCol.LCFD


