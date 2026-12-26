import ColumnLCFDVoteOldRead
import ColumnLCFDOrdinalSigns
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
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP V)
variable (src:LocalStrongSource Z q p S w d T0) {po:Ob_d q p} {c:(hb_model_l Z q).Domain}
variable (F:ActualVoteFamily Z src po c)
local notation "j" => lcVoteHODMap Z po

theorem vote_old_entry {a b G:(hb_model_l Z p).Domain}:
    Rd_entry_d a b G↔Rd_entry_d ((lcVoteHODMap Z po).map a) ((lcVoteHODMap Z po).map b) ((lcVoteHODMap Z po).map G):=
  image_entry_iff_l (lcVoteHODMap Z po).map (lcVoteHODMap Z po).inj (lcVoteHODMap Z po).full (KP.exists_pair (ZF.modelsKP V)) W.1 ..

theorem vote_old_finite_pull {n:(hb_model_l Z p).Domain} (nw:(hb_model_l Z p).mem n F.w0)
    {b:(hb_model_l Z q).Domain} (bf:Fn0_d ((lcVoteHODMap Z po).map n) src.T.κ b):
    ∃b0,Fn0_d n F.k0 b0∧(lcVoteHODMap Z po).map b0=b:=by
  have ωL: (hb_model_l Z q).IsOmega ((lcVoteHODMap Z po).map F.w0):=F.wEq.symm ▸ src.real.1
  have all:=image_fseq_l V W (lcVoteHODMap Z po).map (lcVoteHODMap Z po).inj (lcVoteHODMap Z po).full F.wo ωL F.smallSpec
  obtain ⟨b0,bs,rfl⟩:=((lcVoteHODMap Z po).full F.small b).mp ((all b).mpr ⟨(lcVoteHODMap Z po).map n,(lcVoteHODMap Z po).mem.mpr nw,
    fn0_function_l (ZF.modelsKP W) (F.kEq.symm ▸ bf)⟩)
  exact ⟨b0,(vote_old_fn Z (po:=po)).mpr (F.kEq.symm ▸ bf),rfl⟩

theorem vote_old_ea_test (eq:Bool) {κ i r b:(hb_model_l Z p).Domain}:
    Ea_test_d eq κ i r b↔Ea_test_d eq ((lcVoteHODMap Z po).map κ) ((lcVoteHODMap Z po).map i) ((lcVoteHODMap Z po).map r) ((lcVoteHODMap Z po).map b):=by
  constructor
  · rintro ⟨x,y,xk,yk,ix,ry,h⟩
    refine ⟨(lcVoteHODMap Z po).map x,(lcVoteHODMap Z po).map y,(lcVoteHODMap Z po).mem.mpr xk,(lcVoteHODMap Z po).mem.mpr yk,(vote_old_entry Z).mp ix,(vote_old_entry Z).mp ry,?_⟩
    cases eq
    · exact (lcVoteHODMap Z po).mem.mpr h
    · exact congrArg (lcVoteHODMap Z po).map h
  · rintro ⟨x,y,xk,yk,ix,ry,h⟩
    obtain ⟨x0,x0k,rfl⟩:=((lcVoteHODMap Z po).full κ x).mp xk
    obtain ⟨y0,y0k,rfl⟩:=((lcVoteHODMap Z po).full κ y).mp yk
    refine ⟨x0,y0,x0k,y0k,(vote_old_entry Z).mpr ix,(vote_old_entry Z).mpr ry,?_⟩
    cases eq
    · exact (lcVoteHODMap Z po).mem.mp h
    · exact (lcVoteHODMap Z po).inj h

theorem vote_old_cp {m n κ v a b:(hb_model_l Z p).Domain}:
    Cp0_d m n κ v a b↔Cp0_d ((lcVoteHODMap Z po).map m) ((lcVoteHODMap Z po).map n) ((lcVoteHODMap Z po).map κ) ((lcVoteHODMap Z po).map v) ((lcVoteHODMap Z po).map a) ((lcVoteHODMap Z po).map b):=by
  constructor
  · intro h
    refine ⟨(vote_old_fn Z (po:=po)).mp h.1,?_⟩
    intro i im
    obtain ⟨i0,i0m,rfl⟩:=((lcVoteHODMap Z po).full m i).mp im
    obtain ⟨r,xr,x,xk,ir,rx,ix⟩:=h.2 i0 i0m
    exact ⟨(lcVoteHODMap Z po).map r,(lcVoteHODMap Z po).mem.mpr xr,(lcVoteHODMap Z po).map x,(lcVoteHODMap Z po).mem.mpr xk,(vote_old_entry Z).mp ir,
      (vote_old_entry Z).mp rx,(vote_old_entry Z).mp ix⟩
  · intro h
    refine ⟨(vote_old_fn Z (po:=po)).mpr h.1,?_⟩
    intro i im
    obtain ⟨r,rn,x,xk,ir,rx,ix⟩:=h.2 ((lcVoteHODMap Z po).map i) ((lcVoteHODMap Z po).mem.mpr im)
    obtain ⟨r0,r0n,rfl⟩:=((lcVoteHODMap Z po).full n r).mp rn
    obtain ⟨x0,x0k,rfl⟩:=((lcVoteHODMap Z po).full κ x).mp xk
    exact ⟨r0,r0n,x0,x0k,(vote_old_entry Z).mpr ir,(vote_old_entry Z).mpr rx,(vote_old_entry Z).mpr ix⟩

end
#print axioms vote_old_finite_pull
#print axioms vote_old_ea_test
#print axioms vote_old_cp
end UltimateL.RouteCol.LCFD
