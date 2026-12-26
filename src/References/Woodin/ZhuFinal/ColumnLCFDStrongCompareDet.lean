import ColumnLCFDStrongSourceDet
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 850000

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

/-- A one-good position containing f and g decides each of the three
actual same-source comparison games. -/
theorem strong_source_compare_det {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c f g:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (fo:Ob_d p' f.val) (go:Ob_d p' g.val):
    ∃ A B E A0 B0 E0:(hb_model_l Z q).Domain,
      LCAboveSet C src.D src.T.H src.T.len src.Clock f g A∧
      LCBelowSet C src.D src.T.H src.T.len src.Clock f g B∧
      LCEqualSet C src.D src.T.H src.T.len src.Clock f g E∧
      LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len A A0∧
      LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len B B0∧
      LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len E E0∧
      Det_d I0 src.v src.B src.Tfin A0∧Det_d I0 src.v src.B src.Tfin B0∧Det_d I0 src.v src.B src.Tfin E0 := by
  have liftOD {a:M.Domain} (h:Ob_d p a):Ob_d p' a:=ob_trans_l Z old h
  have od6 : ∀i:Fin 6,Ob_d p' ([src.D,src.T.H,src.T.len,src.Clock,f,g].get i).val := by
    intro i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases cases with h|h|h|h|h|h <;> subst i
    · exact liftOD src.dO
    · exact liftOD src.ho
    · exact liftOD src.lenO
    · exact liftOD src.clockO
    · exact fo
    · exact go
  obtain ⟨A,B,E,ar,br,er,ao,bo,eo⟩:=@local_strong_compare_od M Z S w R x d q p'
    real ord xr deg pair so do' src.D src.T.H src.T.len src.Clock f g od6
  have det {U:(hb_model_l Z q).Domain} (uo:Ob_d p' U.val) :
      ∃V,LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len U V ∧ Det_d I0 src.v src.B src.Tfin V :=
    strong_source_det Z src real ord xr deg pair so do' old good space ct uo
  obtain ⟨A0,ap,ad⟩:=det ao
  obtain ⟨B0,bp,bd⟩:=det bo
  obtain ⟨E0,ep,ed⟩:=det eo
  exact ⟨A,B,E,A0,B0,E0,ar,br,er,ap,bp,ep,ad,bd,ed⟩

end
#print axioms strong_source_compare_det
end UltimateL.RouteCol.LCFD
