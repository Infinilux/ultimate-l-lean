import ColumnLCFDSourceActualMeasurable
import ColumnLCFDVoteTargetSigns
import ColumnLCFDSourceInaccessible
import ColumnLCFDWoodinStrength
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
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (src:LocalStrongSource Z q p S w d T0) {po:Ob_d q p}

/-- One same stopped run for each literal T, one critical ordinal for
ALL target heights. The family law callback is only the concrete
Ex_short laws on the actual canonical vote family, not arbitrary
extender existence. -/
theorem source_ordinal_strength {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d)
    (good:Good 4 S w d T0 p) (space:Fseq_space_d I w w T0)
    {v θ:(hb_model_l Z p).Domain} (vo:(hb_model_l Z p).IsOmega v)
    (eq:θ.val=src.θ.val) (reg:(hb_model_l Z p).IsRegularCardinal IN θ)
    (build:∀(E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests) (c:(hb_model_l Z q).Domain),
      (hb_model_l Z q).mem c E.base.θ→∀F:ActualVoteFamily Z E.base po c,
      Measurable_d IN F.k0→(hb_model_l Z p).mem F.w0 F.k0→(hb_model_l Z p).mem F.k0 F.c0→
      (hb_model_l Z q).mem E.base.z c→Ex_short_d IN F.w0 F.k0 F.c0 F.F):
    LcfdOrdinalStrength (hb_model_zfc_l Z p) v θ:=by
  let j:=lcVoteHODMap Z po
  have g3:Good 3 S w d T0 p:=fun h=>good (vp_ambient_failure_monotone Z 3 S w d T0 p h)
  have g2:Good 2 S w d T0 p:=fun h=>g3 (vp_ambient_failure_monotone Z 2 S w d T0 p h)
  have g1:Good 1 S w d T0 p:=fun h=>g2 (vp_ambient_failure_monotone Z 1 S w d T0 p h)
  intro T _sub
  have θEq:j.map θ=src.θ:=Subtype.ext eq
  obtain ⟨E,tar,_de,thetaE,_be,_ve⟩:=actual_local_strong_source_ext Z src real ord xr deg pair so do'
    (j.map T) (oa_bracket_l.mp (ha_oa_l T.property)) lcfd_extender_tests
  have thEq:j.map θ=E.base.θ:=θEq.trans thetaE.symm
  obtain ⟨κ,kEq,meas⟩:=source_actual_measurable Z E.base real ord xr deg pair so do' po g1 space E.base.T.kθ
  have kθ:(hb_model_l Z p).mem κ θ:=j.mem.mp (thEq.symm ▸ kEq.symm ▸ E.base.T.kθ)
  obtain ⟨ω,_U,ωo,ωk,_um,_np,_uc⟩:=meas.2
  have vk:(hb_model_l Z p).mem v κ:=(Structure.IsOmega.eq_l V.1 ωo vo) ▸ ωk
  refine ⟨κ,kθ,?_⟩
  intro h hθ
  obtain ⟨c0,cθ,hc,kc⟩:=lcfd_two_bound (hb_model_zfc_l Z p) reg.isLimitOrdinal hθ kθ
  let c:=j.map c0
  have ct:(hb_model_l Z q).mem c E.base.θ:=thEq ▸ j.mem.mpr cθ
  obtain ⟨F⟩:=actual_vote_family Z E.base real ord xr deg pair so do' po ct
  have wEq:F.w0=v:=F.wo.eq_l V.1 vo
  have cEq:F.c0=c0:=j.inj F.cEq
  have kEq':F.k0=κ:=j.inj (F.kEq.trans kEq.symm)
  have wk:(hb_model_l Z p).mem F.w0 F.k0:=wEq.symm ▸ kEq'.symm ▸ vk
  have kc':(hb_model_l Z p).mem F.k0 F.c0:=kEq'.symm ▸ cEq.symm ▸ kc
  have kcL:(hb_model_l Z q).mem E.base.T.κ c:=by
    have h:=j.mem.mpr kc'
    rw [F.kEq,F.cEq] at h
    exact h
  have wkL:(hb_model_l Z q).mem E.base.v E.base.T.κ:=by
    have h:=j.mem.mpr wk
    rw [F.wEq,F.kEq] at h
    exact h
  have ωc:(hb_model_l Z q).mem E.base.v c:=
    (E.base.hart.1.mem ct).transitive E.base.T.κ kcL E.base.v wkL
  have zc:(hb_model_l Z q).mem E.base.z c:=(E.base.hart.1.mem ct).transitive E.base.v ωc E.base.z E.base.zw
  have ex:=build E c ct F (kEq'.symm ▸ meas) wk kc' zc
  have signs:=actual_vote_target_signs Z E real ord xr deg pair so do' g2 space ct F T tar.symm
  exact ⟨c0,F.F,cθ,hc,wEq ▸ kEq' ▸ cEq ▸ ex,wEq ▸ kEq' ▸ cEq ▸ signs⟩

end
#print axioms source_ordinal_strength
end UltimateL.RouteCol.LCFD
