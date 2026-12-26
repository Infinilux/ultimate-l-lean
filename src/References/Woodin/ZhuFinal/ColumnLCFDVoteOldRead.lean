import ColumnLCFDActualVoteFamily
import ColumnLCFDVoteGood
import ColumnLCFDSourceFiniteTuple
import ColumnLCFDVoteRankedFIP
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
variable (src:LocalStrongSource Z q p S w d T0) {po:Ob_d q p} {c:(hb_model_l Z q).Domain}
variable (F:ActualVoteFamily Z src po c)
theorem vote_old_fn {a n k:(hb_model_l Z p).Domain}:
    Fn0_d n k a↔Fn0_d ((lcVoteHODMap Z po).map n) ((lcVoteHODMap Z po).map k) ((lcVoteHODMap Z po).map a):=by
  exact ⟨fun h=>fn0_of_function_l (ZF.modelsKP W) (image_function_l (hEN:=W.1) (hPN:=KP.exists_pair (ZF.modelsKP W)) (lcVoteHODMap Z po).map (lcVoteHODMap Z po).inj (lcVoteHODMap Z po).full (fn0_function_l (ZF.modelsKP V) h)),
    fun h=>fn0_of_function_l (ZF.modelsKP V) (function_down W V (lcVoteHODMap Z po) (fn0_function_l (ZF.modelsKP W) h))⟩
theorem vote_old_row {n a U Y:(hb_model_l Z p).Domain}
    (nw:(hb_model_l Z p).mem n F.w0) (na:Fn0_d n F.c0 a) (au:Rd_entry_d a U F.F):
    (hb_model_l Z p).mem Y U↔
      (∀b,(hb_model_l Z p).mem b Y→Fn0_d n F.k0 b)∧
      LCVote C src.D src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o src.T.κ ((lcVoteHODMap Z po).map a) ((lcVoteHODMap Z po).map Y):=by
  have na':Fn0_d ((lcVoteHODMap Z po).map n) c ((lcVoteHODMap Z po).map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have au':Rd_entry_d ((lcVoteHODMap Z po).map a) ((lcVoteHODMap Z po).map U) ((lcVoteHODMap Z po).map F.F):=
    (image_entry_iff_l (lcVoteHODMap Z po).map (lcVoteHODMap Z po).inj (lcVoteHODMap Z po).full (KP.exists_pair (ZF.modelsKP V)) W.1 ..).mp au
  have row:=vote_family_row_read C F.fam au' na'
  constructor
  · intro yu
    obtain ⟨_,types,vote⟩:=(row ((lcVoteHODMap Z po).map Y)).mp ((lcVoteHODMap Z po).mem.mpr yu)
    refine ⟨fun b by'=>(vote_old_fn Z (po:=po)).mpr (F.kEq.symm ▸ types ((lcVoteHODMap Z po).map b) ((lcVoteHODMap Z po).mem.mpr by')),vote⟩
  · rintro ⟨types,vote⟩
    have Ysmall:(hb_model_l Z p).MemberSubset Y F.small:=fun b by'=>(F.smallSpec b).mpr ⟨n,nw,fn0_function_l (ZF.modelsKP V) (types b by')⟩
    have ypow: (hb_model_l Z p).mem Y F.pow:=(F.power Y).mpr Ysmall
    apply (lcVoteHODMap Z po).mem.mp ((row ((lcVoteHODMap Z po).map Y)).mpr ⟨(lcVoteHODMap Z po).mem.mpr ypow,?_,vote⟩)
    intro b by'
    obtain ⟨b0,b0Y,rfl⟩:=((lcVoteHODMap Z po).full Y b).mp by'
    exact F.kEq ▸ (vote_old_fn Z (po:=po)).mp (types b0 b0Y)
end
#print axioms vote_old_row
end UltimateL.RouteCol.LCFD


