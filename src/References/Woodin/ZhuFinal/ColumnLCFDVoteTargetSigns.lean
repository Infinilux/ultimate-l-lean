import ColumnLCFDActualVoteFamily
import ColumnLCFDVoteGoodSign
import ColumnLCFDOrdinalSigns
import YesMetaZFC.Model.Forcing.Collapse.WeakFinite
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal UltimateL.RouteLCFD
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 7000000
section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

/-- Literal old HOD target-subset signs, in the exact short-extender
receiver. All finite tuple spaces in the larger local HOD are images
of the old spaces, so no hidden new subset of a support is introduced. -/
theorem actual_vote_target_signs {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (F:ActualVoteFamily Z E.base po c) (T:(hb_model_l Z p).Domain)
    (tar:(lcVoteHODMap Z po).map T=E.target):
    TupleTSigns F.w0 F.k0 F.c0 F.F T:=by
  let j:=lcVoteHODMap Z po
  intro n z a α D U A nw ze succ ac na za sp au ar
  have imagefn {n κ f:(hb_model_l Z p).Domain}:Fn0_d n κ f↔Fn0_d (j.map n) (j.map κ) (j.map f):=
    image_fn0_weak_iff_l (ZF.modelsKP V) W.1 j.map j.inj j.full
  have ent a b G:Rd_entry_d a b G↔Rd_entry_d (j.map a) (j.map b) (j.map G):=
    image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..
  have nL:(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ j.mem.mpr nw
  have zeL:∀i,¬(hb_model_l Z q).mem i (j.map z):=by
    intro i iz
    obtain ⟨i0,iz0,_⟩:=(j.full z i).mp iz
    exact ze i0 iz0
  have suL: (hb_model_l Z q).SuccessorOf (j.map n) (j.map z):=
    (image_successor_iff_l (ZF.modelsKP V) W.1 j.map j.inj j.full).mp succ
  have naL:Fn0_d (j.map n) c (j.map a):=F.cEq ▸ imagefn.mp na
  have acL:(hb_model_l Z q).mem (j.map α) c:=F.cEq ▸ j.mem.mpr ac
  have DspaceL:∀b,(hb_model_l Z q).mem b (j.map D)↔Fn0_d (j.map n) E.base.T.κ b:=by
    intro b
    constructor
    · intro bd
      obtain ⟨b0,bd0,rfl⟩:=(j.full D b).mp bd
      exact F.kEq ▸ imagefn.mp ((sp b0).mp bd0)
    · intro bf
      have ωL:(hb_model_l Z q).IsOmega (j.map F.w0):=F.wEq.symm ▸ E.base.real.1
      have all:=image_fseq_l V W j.map j.inj j.full F.wo ωL F.smallSpec
      obtain ⟨b0,bm,rfl⟩:=(j.full F.small b).mp ((all b).mpr ⟨j.map n,j.mem.mpr nw,
        fn0_function_l (ZF.modelsKP W) (F.kEq.symm ▸ bf)⟩)
      exact j.mem.mpr ((sp b0).mpr (imagefn.mpr (F.kEq.symm ▸ bf)))
  have yr:∀b,(hb_model_l Z q).mem b (j.map A)↔Fn0_d (j.map n) E.base.T.κ b∧
      ∃β,(hb_model_l Z q).mem β E.target∧Rd_entry_d (j.map z) β b:=by
    intro b
    constructor
    · intro ba
      obtain ⟨b0,ba0,rfl⟩:=(j.full A b).mp ba
      obtain ⟨bd,β,βt,zb⟩:=(ar b0).mp ba0
      exact ⟨(DspaceL _).mp (j.mem.mpr bd),j.map β,tar ▸ j.mem.mpr βt,(ent ..).mp zb⟩
    · rintro ⟨bf,β,βt,zb⟩
      obtain ⟨b0,bd0,rfl⟩:=(j.full D b).mp ((DspaceL b).mpr bf)
      obtain ⟨β0,βt0,rfl⟩:=(j.full T β).mp (tar.symm ▸ βt)
      exact j.mem.mpr ((ar b0).mpr ⟨bd0,β0,βt0,(ent ..).mpr zb⟩)
  have Ap: (hb_model_l Z p).mem A F.pow:=F.power A |>.mpr (fun b ba=>(F.smallSpec b).mpr
    ⟨n,nw,fn0_function_l (ZF.modelsKP V) ((sp b).mp ((ar b).mp ba).1)⟩)
  have auL:Rd_entry_d (j.map a) (j.map U) (j.map F.F):=(ent ..).mp au
  have row:=vote_family_row_read C F.fam auL naL
  have sign:=scalar_good_vote_sign Z E real ord xr deg pair so do' good space ct acL nL zeL suL naL
    ((ent ..).mp za) (oa_bracket_l.mp (ha_oa_l A.property)) yr
  refine ⟨?_,?_⟩
  · intro h
    exact j.mem.mp (tar.symm ▸ sign.mp ((row (j.map A)).mp (j.mem.mpr h)).2.2)
  · intro h
    exact j.mem.mp ((row (j.map A)).mpr ⟨j.mem.mpr Ap,fun b ba=>((yr b).mp ba).1,sign.mpr (tar ▸ j.mem.mpr h)⟩)

end
#print axioms actual_vote_target_signs
end UltimateL.RouteCol.LCFD
