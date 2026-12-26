import ColumnLCFDVoteOldRead
import ColumnLCFDNormalEval
import ColumnLCFDPrincipalAnchor
import ColumnLCFDVoteGood
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 10000000
section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "IN" => kp_pair_l (ZF.modelsKP V)
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)
theorem actual_vote_principal {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (F:ActualVoteFamily Z E.base po c) (kc:(hb_model_l Z p).mem F.k0 F.c0)
    {n a U:(hb_model_l Z p).Domain} (nw:(hb_model_l Z p).mem n F.w0)
    (na:Fn0_d n F.k0 a) (au:Rd_entry_d a U F.F):
    ∀ A,(hb_model_l Z p).mem A U↔(∀s,(hb_model_l Z p).mem s A→Fn0_d n F.k0 s)∧(hb_model_l Z p).mem a A:=by
  let j:=lcVoteHODMap Z po
  have nwL:(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ j.mem.mpr nw
  have naL:Fn0_d (j.map n) E.base.T.κ (j.map a):=F.kEq ▸ (vote_old_fn Z (po:=po)).mp na
  have kcL:(hb_model_l Z q).mem E.base.T.κ c:=by
    have h:(hb_model_l Z q).mem ((lcVoteHODMap Z po).map F.k0) ((lcVoteHODMap Z po).map F.c0):=j.mem.mpr kc
    rw [F.kEq,F.cEq] at h;exact h
  have naC:Fn0_d n F.c0 a:=na.mono_target_l (F.co.transitive.memberSubset kc)
  have naCL:Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp naC
  have zc:(hb_model_l Z q).mem E.base.z c:=by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) ((E.base.real.1.isOrdinal (ZF.modelsKP W)).mem E.base.zw) (E.base.hart.1.mem ct) with eq|lt|gt
    · exact (E.base.ze E.base.T.κ (eq.symm ▸ kcL)).elim
    · exact lt
    · exact (E.base.ze c gt).elim
  have ao:Ob_d p (j.map a).val:=oa_bracket_l.mp (ha_oa_l a.property)
  obtain ⟨G,f,p',fr,rank,asub,pp,good1⟩:=source_good_finite_tuple Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct zc nwL naCL ao 1 good
  have old:Ob_d p' p:=(ordered_pair_ob Z pp).1
  have fo:Ob_d p' f.val:=(ordered_pair_ob Z pp).2
  have so':Ob_d p' S:=ob_trans_l Z old so
  have do'':Ob_d p' d:=ob_trans_l Z old do'
  intro A
  have Ao:Ob_d p' (j.map A).val:=ob_trans_l Z old (oa_bracket_l.mp (ha_oa_l A.property))
  obtain ⟨B,br,bo,biff⟩:=vote_good_read Z E real ord xr deg pair so' do'' old good1 space ct fr rank nwL naCL asub fo Ao
  have common Test (large:StrongStageLarge Z E.base c Test):∃j,(hb_model_l Z q).mem j E.base.T.len∧(hb_model_l Z q).mem j Test∧
      ∃s:StampedStage C E.base.T.Q E.base.θ E.base.B E.base.T.P E.base.T.F E.base.T.H E.base.T.len E.base.T.κ j,
      ∃G',LCTupleRank C E.base.D s.c f G'∧(hb_model_l Z q).MemberSubset (lcVoteHODMap Z po |>.map a) G':=
    principal_anchor_common Z E real ord xr deg pair so do' good so' do'' old good1 space ct kcL nwL naL fr rank asub fo (ob_trans_l Z old ao) large
  have row:=vote_old_row Z E.base F (Y:=A) nw naC au
  constructor
  · intro Au
    obtain ⟨types,vote⟩:=row.mp Au
    obtain ⟨i,ii,ib,s,G',rank',asub'⟩:=common B (biff.mp vote)
    obtain ⟨G'',rank'',a',a'A,a'fn,a'sub⟩:=(vote_set_stage_read C E.base.T ii s br).mp ib
    obtain rfl:=strong_tuple_unique Z E rank' rank''
    obtain rfl:=tuple_prefix_unique C (strong_tuple_type Z E rank').1 naL a'fn asub' a'sub
    exact ⟨types,j.mem.mp a'A⟩
  · rintro ⟨types,aA⟩
    obtain ⟨Pay,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair so' do'' old good1 space ct bo
    have hZF:(hb_model_l Z q).Models ZF:=W
    have hKP:=ZF.modelsKP hZF
    obtainₛ Bc,bcr:=⟪i∈E.base.T.len | i∉B⟫
    rcases gx_determined_large C (z:=E.base.z) (o:=E.base.o) (fun i h=>((br i).mp h).1) bcr pay det with yes|bad
    · exact row.mpr ⟨types,biff.mpr yes⟩
    · obtain ⟨i,ii,ic,s,G',rank',asub'⟩:=common Bc bad
      exact (((bcr i).mp ic).2 ((vote_set_stage_read C E.base.T ii s br).mpr ⟨G',rank',j.map a,j.mem.mpr aA,naL,asub'⟩)).elim
end
#print axioms actual_vote_principal
end UltimateL.RouteCol.LCFD
