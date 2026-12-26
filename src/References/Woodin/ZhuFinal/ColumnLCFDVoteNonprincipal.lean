import ColumnLCFDScalarBridge
import ColumnLCFDVoteOldRead
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 8000000
section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)
theorem actual_vote_nonprincipal {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 2 S w d T0 p)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (F:ActualVoteFamily Z E.base po c) (kc:(hb_model_l Z p).mem F.k0 F.c0)
    {a U i α:(hb_model_l Z p).Domain} (au:Rd_entry_d a U F.F) (ia:Rd_entry_d i α a)
    (ak:¬(hb_model_l Z p).mem α F.k0):Ed_nonprincipal_d U:=by
  let j:=lcVoteHODMap Z po
  intro b Y sing yu
  obtain ⟨n,nw,af⟩:=(F.supSpec a).mp ((F.dom a).mpr ⟨U,au⟩)
  have na:=fn0_of_function_l (ZF.modelsKP V) af
  have in':=(na.bound_l ia).1
  have row:=vote_old_row Z E.base F (Y:=Y) nw na au
  obtain ⟨types,vote⟩:=row.mp yu
  have bY:(hb_model_l Z p).mem b Y:=(sing b).mpr rfl
  have bfn:=types b bY
  obtain ⟨β,βk,ib⟩:=bfn.2.1 i in'
  have neq:α≠β:=fun eq=>ak (eq.symm ▸ βk)
  have ent a b G:Rd_entry_d a b G↔Rd_entry_d (j.map a) (j.map b) (j.map G):=
    image_entry_iff_l j.map j.inj j.full (KP.exists_pair (ZF.modelsKP V)) W.1 ..
  have nwL:(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ j.mem.mpr nw
  have iw:(hb_model_l Z q).mem (j.map i) E.base.v:=(E.base.real.1.isOrdinal (ZF.modelsKP W)).transitive (j.map n) nwL _ (j.mem.mpr in')
  have naL:Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have βkL:(hb_model_l Z q).mem (j.map β) E.base.T.κ:=F.kEq ▸ j.mem.mpr βk
  have βcL:(hb_model_l Z q).mem (j.map β) c:=F.cEq ▸ j.mem.mpr (F.co.transitive F.k0 kc β βk)
  obtain ⟨code,F0,V0,cr,rank,asub,Vread,Vlarge⟩:=(vote_read C naL nwL).mp vote
  have iF0:Rd_entry_d (j.map i) (j.map α) F0:=by
    obtain ⟨p,pa,pm⟩:=(ent ..).mp ia
    exact ⟨p,pa,asub p pm⟩
  obtain ⟨fc,Sel,pC,fcr,sc,sf,scalar,pc,gc⟩:=strong_source_good_rank Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct βcL 1 good
  obtain ⟨tag,tagSpec⟩:=eta_tag_exists W E.base.real E.base.zw fcr
  obtain ⟨G,grank,gconst⟩:=scalar_tuple Z E.base fcr tagSpec scalar
  obtain ⟨B1,l1,r1⟩:=scalar_anchor_large Z E ct fcr βkL scalar
  obtain ⟨B2,l2,r2⟩:=strong_tuple_compare_large Z E ct cr tagSpec.1 rank grank
  obtain ⟨t,tt,tv,t1,t2⟩:=source_claim_three Z E.base ct V0 B1 B2 Vlarge l1 l2
  obtain ⟨s⟩:=E.base.T.stage t tt
  obtain ⟨F',rank',b',bY',bfn',bsub⟩:=(vote_set_stage_read C E.base.T tt s Vread).mp tv
  obtain ⟨b0,b0Y,rfl⟩:=(j.full Y b').mp bY'
  obtain rfl:=(sing b0).mp b0Y
  have iF':Rd_entry_d (j.map i) (j.map β) F':=by
    obtain ⟨p,pa,pm⟩:=(ent ..).mp ib
    exact ⟨p,pa,bsub p pm⟩
  obtain ⟨G',grank',gconst'⟩:=scalar_tuple Z E.base fcr tagSpec (r1 t t1 s)
  obtain ⟨F'',G'',rank'',grank'',cmp⟩:=r2 t t2 s
  obtain rfl:=strong_tuple_unique Z E rank' rank''
  obtain rfl:=strong_tuple_unique Z E grank' grank''
  have eq: j.map α=j.map β:=(cmp (j.map i) iw E.base.z E.base.zw (j.map α) (j.map β) (j.map β) (j.map β)
    iF0 (gconst E.base.z E.base.zw) iF' (gconst' E.base.z E.base.zw)).1.mpr rfl
  exact neq (j.inj eq)
end
#print axioms actual_vote_nonprincipal
end UltimateL.RouteCol.LCFD
