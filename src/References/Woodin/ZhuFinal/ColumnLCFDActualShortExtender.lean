import ColumnLCFDVoteOldAtoms
import ColumnLCFDVoteOldCoherent
import ColumnLCFDVoteNormal
import ColumnLCFDVoteNonprincipal
import ColumnLCFDVotePrincipal
import ColumnLCFDVoteMeasuresComplete
import ColumnLCFDVoteCountable
import ColumnLCFDStrengthAssemble
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF LargeCardinal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.Model.Forcing.Internal UltimateL.RouteLCFD
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 6500000
section
variable {q p S w d T0:M.Domain}
local notation "N" => hb_model_l Z p
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "V" => hb_model_zf_l Z p
local notation "C" => hb_model_zfc_l Z q
local notation "IN" => kp_pair_l (ZF.modelsKP V)
variable (E:LocalStrongSourceExt Z q p S w d T0 lcfd_extender_tests)

theorem actual_short_vote_extender {R x:M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p S) (do':Ob_d p d) {po:Ob_d q p}
    (good:Good 4 S w d T0 p) (space:Fseq_space_d I w w T0)
    {c:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c E.base.θ)
    (F:ActualVoteFamily Z E.base po c) (meas:Measurable_d IN F.k0)
    (wk:(hb_model_l Z p).mem F.w0 F.k0) (kc:(hb_model_l Z p).mem F.k0 F.c0)
    (zc:(hb_model_l Z q).mem E.base.z c):
    Ex_short_d IN F.w0 F.k0 F.c0 F.F:=by
  have g3:Good 3 S w d T0 p:=fun h=>good (vp_ambient_failure_monotone Z 3 S w d T0 p h)
  have g2:Good 2 S w d T0 p:=fun h=>g3 (vp_ambient_failure_monotone Z 2 S w d T0 p h)
  have reg:=Measurable_d.regular_l IN V meas
  have lim: ∀a,(hb_model_l Z p).mem a F.k0→∃b,(hb_model_l Z p).mem b F.k0∧(hb_model_l Z p).SuccessorOf b a:=by
    intro α ak
    obtain ⟨a0,aκ,αa⟩:=reg.isLimitOrdinal.2.2 α ak
    obtain ⟨β,suc⟩:=KP.exists_successor (ZF.modelsKP V) α
    have oκ:=reg.isCardinal.1
    have ob:=oκ.mem aκ
    have incl:(hb_model_l Z p).MemberSubset β a0:=by
      intro x xb
      rcases (suc x).mp xb with xa|eq
      · exact ob.transitive α αa x xa
      · exact (V.1.eq_of_same_members _ _ eq).symm ▸ αa
    rcases (KP.successor_isOrdinal (ZF.modelsKP V) (oκ.mem ak) suc).trichotomy V.1 ob
      (KP.difference_exists_d (ZF.modelsKP V)) (KP.intersection_exists_d (ZF.modelsKP V) β a0) with eq|bb|nb
    · exact ⟨β,(V.1.eq_of_same_members _ _ eq).symm ▸ aκ,suc⟩
    · exact ⟨β,oκ.transitive a0 aκ β bb,suc⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP V) a0 (incl a0 nb)).elim
  obtain ⟨measures,complete⟩:=actual_vote_measures_complete Z E F real ord xr deg pair so do' g2 space ct zc wk lim
  have coh:=actual_vote_coherent Z E real ord xr deg pair so do' g3 space ct zc F
  have atoms:=actual_vote_atoms Z E real ord xr deg pair so do' g2 space ct zc F
  have normal:=actual_vote_normal Z E real ord xr deg pair so do' good space ct F wk kc
  refine ⟨⟨F.wo,meas.1,wk,F.co,kc,F.fn,measures,coh,complete,atoms,normal,?_,?_⟩,?_⟩
  · intro n a U nw na au
    exact actual_vote_principal Z E real ord xr deg pair so do' g2 space ct F kc nw na au
  · intro a U i α au ia ak
    exact actual_vote_nonprincipal Z E real ord xr deg pair so do' g2 ct F kc au ia ak
  · intro H t levels fiber
    exact actual_vote_countable Z E F real ord xr deg pair so do' g2 space ct
      (ZFC.dc_l IN (hb_model_zfc_l Z p) F.wo) levels fiber

end

/-- Actual local 5.35 in the genuine Hb_p, fixed exact local real Hartogs.
No abstract extender/base/measure hypothesis remains. -/
theorem source_actual_woodin {q p S w d T0 R x:M.Domain}
    (src:LocalStrongSource Z q p S w d T0)
    (real:Baire_d I w R) (ad:AD_d I) (dc:Dc_d I w)
    (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (cap:∀y,M.mem y R→(RelLe S y x↔Ob_d q y))
    (so:Ob_d p S) (do':Ob_d p d) (po:Ob_d q p)
    (good:Good 4 S w d T0 p) (space:Fseq_space_d I w w T0):
    ∃θ:(hb_model_l Z p).Domain,θ.val=src.θ.val∧
      Woodin_d (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z p))) θ:=by
  have g3:Good 3 S w d T0 p:=fun h=>good (vp_ambient_failure_monotone Z 3 S w d T0 p h)
  have g2:Good 2 S w d T0 p:=fun h=>g3 (vp_ambient_failure_monotone Z 2 S w d T0 p h)
  have g1:Good 1 S w d T0 p:=fun h=>g2 (vp_ambient_failure_monotone Z 1 S w d T0 p h)
  obtain ⟨v,θ,_vw,eq,vo,vθ,reg,sl,_ct,_onto⟩:=source_hod_inaccessible_column Z real ad dc ord xr deg pair cap so do' po g1 space src
  have h:=source_ordinal_strength Z src (po:=po) real ord xr deg pair so do' good space vo eq reg
    (fun E c ct F meas wk kc zc=>actual_short_vote_extender Z E real ord xr deg pair so do' good space ct F meas wk kc zc)
  exact ⟨θ,eq,lcfd_ordinal_strength_woodin (hb_model_zfc_l Z p) vo vθ reg sl h⟩

#print axioms actual_short_vote_extender
#print axioms source_actual_woodin
end UltimateL.RouteCol.LCFD
