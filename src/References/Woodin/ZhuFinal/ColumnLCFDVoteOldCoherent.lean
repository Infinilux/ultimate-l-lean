import ColumnLCFDVoteOldImages
import ColumnLCFDVoteCoherenceStages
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

theorem actual_vote_coherent {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 3 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (zc:(hb_model_l Z q).mem E.base.z c)
    (F:ActualVoteFamily Z E.base po c):
    Es_coherent_d I0 F.w0 F.k0 F.c0 F.F:=by
  let j:=lcVoteHODMap Z po
  intro m n v a b U V0 A mw nw vf na nb av bu at'
  have hZF : (hb_model_l Z p).Models ZF := V
  have hKP := ZF.modelsKP hZF
  obtainₛ Y,yr0:=⟪s∈F.small | Fn0_d(n,F.k0,s)∧∃t∈A,Cp0_d(m,n,F.k0,v,s,t)⟫
  have yr:Es_pull_d m n F.k0 v A Y:=by
    intro s
    exact (yr0 s).trans ⟨And.right,fun h=>⟨(F.smallSpec s).mpr ⟨n,nw,fn0_function_l hKP h.1⟩,h⟩⟩
  have nL:(hb_model_l Z q).mem (j.map n) E.base.v:=F.wEq ▸ j.mem.mpr nw
  have mL:(hb_model_l Z q).mem (j.map m) E.base.v:=F.wEq ▸ j.mem.mpr mw
  have naL:Fn0_d (j.map n) c (j.map a):=F.cEq ▸ (vote_old_fn Z (po:=po)).mp na
  have nbL:Cp0_d (j.map m) (j.map n) c (j.map v) (j.map a) (j.map b):=
    F.cEq ▸ (vote_old_cp Z (po:=po)).mp nb
  have YL:Es_pull_d (j.map m) (j.map n) E.base.T.κ (j.map v) (j.map A) (j.map Y):=by
    intro s
    constructor
    · intro sy
      obtain ⟨s0,sy0,rfl⟩:=(j.full Y s).mp sy
      obtain ⟨sf,t,ta,cp⟩:=(yr s0).mp sy0
      exact ⟨F.kEq ▸ (vote_old_fn Z (po:=po)).mp sf,j.map t,j.mem.mpr ta,F.kEq ▸ (vote_old_cp Z (po:=po)).mp cp⟩
    · rintro ⟨sf,t,ta,cp⟩
      obtain ⟨s0,sf0,rfl⟩:=vote_old_finite_pull Z E.base F nw sf
      obtain ⟨t0,t0a,rfl⟩:=(j.full A t).mp ta
      exact j.mem.mpr ((yr s0).mpr ⟨sf0,t0,t0a,(vote_old_cp Z (po:=po)).mpr (F.kEq.symm ▸ cp)⟩)
  obtain ⟨F0,f,pC,fr,rf,af,pp,gc⟩:=source_good_finite_tuple Z E.base real ord xr deg pair so do'
    (ob_parameter_l Z p) ct zc nL naL (oa_bracket_l.mp (ha_oa_l a.property)) 2 good
  have old:Ob_d pC p:=(ordered_pair_ob Z pp).1
  have fo:Ob_d pC f.val:=(ordered_pair_ob Z pp).2
  have lift {b:M.Domain} (h:Ob_d p b):Ob_d pC b:=ob_trans_l Z old h
  obtain ⟨G0,g,pD,gr,rg,bg,pp',gd⟩:=source_good_finite_tuple Z E.base real ord xr deg pair (lift so) (lift do')
    old ct zc mL nbL.1 (lift (oa_bracket_l.mp (ha_oa_l b.property))) 1 gc
  have old':Ob_d pD pC:=(ordered_pair_ob Z pp').1
  have go:Ob_d pD g.val:=(ordered_pair_ob Z pp').2
  have op:Ob_d pD p:=ob_trans_l Z old' old
  have lift' {b:M.Domain} (h:Ob_d p b):Ob_d pD b:=ob_trans_l Z op h
  have yo:Ob_d p Y.val:=oa_bracket_l.mp (ha_oa_l Y.property)
  obtain ⟨VV,vr,vo,vvote⟩:=vote_good_read Z E real ord xr deg pair (lift' so) (lift' do') op gd space
    (Y:=j.map Y) ct fr rf nL naL af (ob_trans_l Z old' fo) (lift' yo)
  obtain ⟨UU,ur,uo,uvote⟩:=vote_good_read Z E real ord xr deg pair (lift' so) (lift' do') op gd space
    (Y:=j.map A) ct gr rg mL nbL.1 bg go (lift' (oa_bracket_l.mp (ha_oa_l A.property)))
  obtain ⟨P,pay,det⟩:=strong_source_det Z E.base real ord xr deg pair (lift' so) (lift' do') op gd space ct vo
  obtain ⟨Q,pay',det'⟩:=strong_source_det Z E.base real ord xr deg pair (lift' so) (lift' do') op gd space ct uo
  obtain ⟨B,bl,cmp⟩:=vote_coherence_stages Z E ct fr gr rf rg nL mL ((vote_old_fn Z (po:=po)).mp vf) naL nbL af bg YL vr ur
  have iff:=vote_coherent_large Z E ct bl cmp (fun i ii=>((vr i).mp ii).1) (fun i ii=>((ur i).mp ii).1) pay pay' det det'
  have rv:=vote_old_row Z E.base F nw na av (Y:=Y)
  have ru:=vote_old_row Z E.base F mw nb.1 bu (Y:=A)
  refine ⟨Y,yr,?_⟩
  constructor
  · intro yv
    have lv:=vvote.mp (rv.mp yv).2
    exact ru.mpr ⟨at',uvote.mpr (iff.mp lv)⟩
  · intro au
    have lu:=uvote.mp (ru.mp au).2
    exact rv.mpr ⟨fun s sy=>((yr s).mp sy).1,vvote.mpr (iff.mpr lu)⟩

end
#print axioms actual_vote_coherent
end UltimateL.RouteCol.LCFD
