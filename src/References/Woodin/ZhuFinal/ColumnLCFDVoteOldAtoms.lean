import ColumnLCFDVoteOldImages
import ColumnLCFDVoteAtomStages
import ColumnLCFDSourceFiniteTuple
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2200000
section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem actual_vote_atoms {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (zc:(hb_model_l Z q).mem E.base.z c)
    (F:ActualVoteFamily Z E.base po c):
    Ea_atoms_d F.w0 F.k0 F.c0 F.F:=by
  let j:=lcVoteHODMap Z po
  intro eq n a U i r α β nw na au ia rb
  have hZF : (hb_model_l Z p).Models ZF := V
  have hKP := ZF.modelsKP hZF
  have existsY:∃Y:(hb_model_l Z p).Domain,∀b,(hb_model_l Z p).mem b Y↔
      Fn0_d n F.k0 b∧Ea_test_d eq F.k0 i r b:=by
    cases eq
    · obtainₛ Y,yr0:=⟪b∈F.small | Fn0_d(n,F.k0,b)∧∃s∈F.k0,∃t∈F.k0,
        rd_entry0_sat_l(i,s,b)∧rd_entry0_sat_l(r,t,b)∧s∈t⟫
      refine ⟨Y,fun b=>?_⟩
      constructor
      · intro bY
        obtain ⟨_,bf,s,sk,t,tk,is,rt,cmp⟩:=(yr0 b).mp bY
        exact ⟨bf,s,t,sk,tk,is,rt,cmp⟩
      · rintro ⟨bf,s,t,sk,tk,is,rt,cmp⟩
        exact (yr0 b).mpr ⟨(F.smallSpec b).mpr ⟨n,nw,fn0_function_l hKP bf⟩,bf,s,sk,t,tk,is,rt,cmp⟩
    · obtainₛ Y,yr0:=⟪b∈F.small | Fn0_d(n,F.k0,b)∧∃s∈F.k0,∃t∈F.k0,
        rd_entry0_sat_l(i,s,b)∧rd_entry0_sat_l(r,t,b)∧s=t⟫
      refine ⟨Y,fun b=>?_⟩
      constructor
      · intro bY
        obtain ⟨_,bf,s,sk,t,tk,is,rt,cmp⟩:=(yr0 b).mp bY
        exact ⟨bf,s,t,sk,tk,is,rt,cmp⟩
      · rintro ⟨bf,s,t,sk,tk,is,rt,cmp⟩
        exact (yr0 b).mpr ⟨(F.smallSpec b).mpr ⟨n,nw,fn0_function_l hKP bf⟩,bf,s,sk,t,tk,is,rt,cmp⟩
  obtain ⟨Y,yr⟩:=existsY
  have nL:(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ j.mem.mpr nw
  have naL:Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have YL b:(hb_model_l Z q).mem b (j.map Y)↔Fn0_d (j.map n) E.base.T.κ b∧
      Ea_test_d eq E.base.T.κ (j.map i) (j.map r) b:=by
    constructor
    · intro by'
      obtain ⟨b0,by0,rfl⟩:=(j.full Y b).mp by'
      exact ⟨F.kEq ▸ (vote_old_fn Z (po:=po)).mp ((yr b0).mp by0).1,
        F.kEq ▸ (vote_old_ea_test Z (po:=po) eq).mp ((yr b0).mp by0).2⟩
    · rintro ⟨bf,bt⟩
      obtain ⟨b0,bf0,rfl⟩:=vote_old_finite_pull Z E.base F nw bf
      exact j.mem.mpr ((yr b0).mpr ⟨bf0,(vote_old_ea_test Z (po:=po) eq).mpr (F.kEq.symm ▸ bt)⟩)
  obtain ⟨F0,f,pC,fr,rf,af,pp,gc⟩:=source_good_finite_tuple Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct zc nL naL (oa_bracket_l.mp (ha_oa_l a.property)) 1 good
  have old:Ob_d pC p:=(ordered_pair_ob Z pp).1
  have fo:Ob_d pC f.val:=(ordered_pair_ob Z pp).2
  have lift {b:M.Domain} (h:Ob_d p b):Ob_d pC b:=ob_trans_l Z old h
  have yo:Ob_d p Y.val:=oa_bracket_l.mp (ha_oa_l Y.property)
  obtain ⟨V0,vr,vo,vote⟩:=vote_good_read Z E real ord xr deg pair (lift so) (lift do') old gc space
    (Y:=j.map Y) ct fr rf nL naL af fo (lift yo)
  obtain ⟨Pay,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair (lift so) (lift do') old gc space ct vo
  have atoms:=vote_atom_large Z E eq ct fr rf nL naL af ((vote_old_entry Z (po:=po)).mp ia) ((vote_old_entry Z (po:=po)).mp rb) YL vr pay det
  have oldiff:(if eq then j.map α=j.map β else (hb_model_l Z q).mem (j.map α) (j.map β))↔
      (if eq then α=β else (hb_model_l Z p).mem α β):=by
    cases eq
    · change (hb_model_l Z q).mem (j.map α) (j.map β)↔(hb_model_l Z p).mem α β
      exact j.mem
    · change j.map α=j.map β↔α=β
      exact ⟨fun h=>j.inj h,congrArg j.map⟩
  have row:=vote_old_row Z E.base F nw na au (Y:=Y)
  refine ⟨Y,yr,?_⟩
  constructor
  · intro yu
    have lv:=vote.mp (row.mp yu).2
    exact oldiff.mp (atoms.mp lv)
  · intro aa
    have lv:=atoms.mpr (oldiff.mpr aa)
    exact row.mpr ⟨fun b by'=>((yr b).mp by').1,vote.mpr lv⟩

end
#print axioms actual_vote_atoms
end UltimateL.RouteCol.LCFD
