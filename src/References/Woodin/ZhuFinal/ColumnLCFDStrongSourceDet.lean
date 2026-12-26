import ColumnLCFDStrongGoodRank
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 600000

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

theorem strong_source_det {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c U:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (uo:Ob_d p' U.val) :
    ∃V,LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len U V ∧ Det_d I0 src.v src.B src.Tfin V := by
  have liftOD {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.hart.1.mem ct)
  have od9 : ∀i:Fin 9,Ob_d p' ([src.v,src.B,src.Ar,src.J,src.T.Q,src.T.H,c,src.T.len,U].get i).val := by
    intro i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
    rcases cases with h|h|h|h|h|h|h|h|h <;> subst i
    · exact liftOD src.vo
    · exact liftOD src.bo
    · exact liftOD src.aro
    · exact liftOD src.jo
    · exact liftOD src.qo
    · exact liftOD src.ho
    · exact co
    · exact liftOD src.lenO
    · exact uo
  exact @local_gx_determinacy M Z S w R x d q p' T0 real ord xr deg pair so do'
    good space src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin U
    src.vw src.dd src.tt src.real od9

end
#print axioms strong_source_det
end UltimateL.RouteCol.LCFD
