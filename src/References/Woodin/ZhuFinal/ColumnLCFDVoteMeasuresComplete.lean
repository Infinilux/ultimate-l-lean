import ColumnLCFDVoteOldFIP
import ColumnLCFDVoteFiberTree
import ColumnLCFDVoteRowDecision
import ColumnLCFDSourceActualMeasurable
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
set_option maxHeartbeats 12000000 in
theorem vote_row_measure_complete {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    (ct:(hb_model_l Z q).mem c E.base.θ) (zc:(hb_model_l Z q).mem E.base.z c)
    (wk:(hb_model_l Z p).mem F.w0 F.k0)
    (lim:∀a,(hb_model_l Z p).mem a F.k0→∃b,(hb_model_l Z p).mem b F.k0∧(hb_model_l Z p).SuccessorOf b a)
    {n a U D:(hb_model_l Z p).Domain}
    (nw:(hb_model_l Z p).mem n F.w0) (na:Fn0_d n F.c0 a) (au:Rd_entry_d a U F.F)
    (Dread:∀b,(hb_model_l Z p).mem b D↔Fn0_d n F.k0 b):
    Maximal_d D U∧Ed_complete_d F.k0 D U:=by
  let j:=lcVoteHODMap Z po
  have nw':(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ (lcVoteHODMap Z po).mem.mpr nw
  have na':Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have ao:Ob_d p (j.map a).val:=oa_bracket_l.mp (ha_oa_l a.property)
  obtain ⟨A,f,pC,fr,rank,asub,pc,g1⟩:=source_good_finite_tuple Z E.base real ord xr deg pair so do' (ob_parameter_l Z p) ct zc nw' na' ao 1 good
  have old:Ob_d pC p:=(ordered_pair_ob Z pc).1
  have fo:Ob_d pC f.val:=(ordered_pair_ob Z pc).2
  have so':Ob_d pC S:=ob_trans_l Z old so
  have do'':Ob_d pC d:=ob_trans_l Z old do'
  obtain ⟨b,bf,_⟩:=ZF.exists_constantFunction V IN (source:=n) wk
  have Dne:∃b,(hb_model_l Z p).mem b D:=⟨b,(Dread b).mpr (fn0_of_function_l (ZF.modelsKP V) bf)⟩
  have fip {γ Y:(hb_model_l Z p).Domain} (γκ:(hb_model_l Z p).mem γ F.k0)
      (yf:(hb_model_l Z p).IsSetFunctionFromTo IN Y γ U):
      ∃b,(hb_model_l Z p).mem b D∧∀i B,(hb_model_l Z p).mem i γ→Rd_entry_d i B Y→(hb_model_l Z p).mem b B:=
    vote_fixed_row_fip Z E F real ord xr deg pair so' do'' old g1 space ct nw na au Dread Dne fr rank asub fo γκ yf
  have cc:FilterZF.Cc_d F.w0 D U:=fun Y yf=>fip wk (fn0_function_l (ZF.modelsKP V) yf)
  obtain ⟨top,dec⟩:=vote_fixed_row_decision Z E F real ord xr deg pair so' do'' old g1 space ct nw na au Dread fr rank asub fo
  have sub B (bu:(hb_model_l Z p).mem B U):(hb_model_l Z p).MemberSubset B D:=
    fun b bb=>(Dread b).mpr (((vote_old_row Z E.base F nw na au).mp bu).1 b bb)
  obtain ⟨ultra,_⟩:=gx_filter_logic (hb_model_zfc_l Z p) F.wo cc sub top dec
  refine ⟨ultra,least_failure_complete (hb_model_zfc_l Z p) ultra lim ?_⟩
  intro γ γκ bad
  obtain ⟨Y,yf,no⟩:=bad
  obtain ⟨b,bD,all⟩:=fip γκ (fn0_function_l (ZF.modelsKP V) yf)
  obtain ⟨i,ig,B,_,ib,nb⟩:=no b bD
  exact nb (all i B ig ib)

set_option maxHeartbeats 12000000 in
theorem actual_vote_measures_complete {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (good:Good 2 S w d T0 p) (space:Fseq_space_d I w w T0)
    (ct:(hb_model_l Z q).mem c E.base.θ) (zc:(hb_model_l Z q).mem E.base.z c)
    (wk:(hb_model_l Z p).mem F.w0 F.k0)
    (lim:∀a,(hb_model_l Z p).mem a F.k0→∃b,(hb_model_l Z p).mem b F.k0∧(hb_model_l Z p).SuccessorOf b a):
    Em_family_d F.w0 F.k0 F.c0 F.F∧
      ∀ n a U D, Fn0_d n F.c0 a → Rd_entry_d a U F.F →
        (∀ b,(hb_model_l Z p).mem b D↔Fn0_d n F.k0 b)→Ed_complete_d F.k0 D U:=by
  have hZF:(hb_model_l Z p).Models ZF:=V
  have hKP:=ZF.modelsKP hZF
  have lengths {a U:(hb_model_l Z p).Domain} (au:Rd_entry_d a U F.F):
      ∃n,(hb_model_l Z p).mem n F.w0∧Fn0_d n F.c0 a:=by
    obtain ⟨n,nw,na⟩:=(F.supSpec a).mp ((F.dom a).mpr ⟨U,au⟩)
    exact ⟨n,nw,fn0_of_function_l hKP na⟩
  refine ⟨⟨?_,F.fn.2,?_⟩,?_⟩
  · intro n a nw na
    exact (F.dom a).mp ((F.supSpec a).mpr ⟨n,nw,fn0_function_l hKP na⟩)
  · intro a U au
    obtain ⟨n,nw,na⟩:=lengths au
    obtainₛ D,dr:=⟪b∈F.small | Fn0_d(n,F.k0,b)⟫
    have dspec b:(hb_model_l Z p).mem b D↔Fn0_d n F.k0 b:=
      (dr b).trans ⟨fun h=>h.2,fun h=>⟨(F.smallSpec b).mpr ⟨n,nw,fn0_function_l hKP h⟩,h⟩⟩
    exact ⟨n,D,nw,na,dspec,(vote_row_measure_complete Z E F real ord xr deg pair so do' good space ct zc wk lim nw na au dspec).1⟩
  · intro n a U D na au dspec
    obtain ⟨m,mw,ma⟩:=lengths au
    obtain rfl:=na.domain_eq_l V.1 ma
    exact (vote_row_measure_complete Z E F real ord xr deg pair so do' good space ct zc wk lim mw na au dspec).2
end
#print axioms actual_vote_measures_complete
end UltimateL.RouteCol.LCFD

