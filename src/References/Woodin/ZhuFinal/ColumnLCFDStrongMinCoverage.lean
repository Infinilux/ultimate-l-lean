import ColumnLCFDStrongCompareDet
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1400000

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

def StrongNoEqual (c g:(hb_model_l Z q).Domain) : Prop :=
  ∀ i f E,(hb_model_l Z q).mem f src.B→LCProxyCodeRank C src.D c f i→
    LCEqualSet C src.D src.T.H src.T.len src.Clock f g E→¬StrongStageLarge Z src c E

def StrongAboveCoverage (c g η:(hb_model_l Z q).Domain) : Prop :=
  ∀i,(hb_model_l Z q).mem i c→(hb_model_l Z q).mem i η→
    ∃fc Sel E0,(hb_model_l Z q).mem fc src.B∧LCSelectorCode W src.v src.B src.Tfin src.Qf src.Jf fc Sel∧
      (hb_model_l Z q).IsSetFunctionFromTo I0 Sel src.B src.B∧
      LCProxyCodeRank C src.D c fc i∧LCAboveSet C src.D src.T.H src.T.len src.Clock fc g E0∧
      StrongStageLarge Z src c E0

/-- Exact Step 1 coverage for the original two-good position, after
choosing the least cut eta. The additional Good move is made separately
for each rank; it is not a choice of a family of real generators. -/
theorem strong_source_min_coverage {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 2 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c g η:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ)
    (gf:(hb_model_l Z q).IsSetFunctionFromTo I0 g src.T.κ src.T.κ)
    (go:Ob_d p' g.val)
    (min:∀i,(hb_model_l Z q).mem i η→¬LCBelowCandidate C src.D src.v src.B src.Ar src.J src.T.Q
      src.T.H c src.T.len src.Tfin src.z src.o src.Clock g i)
    (no:StrongNoEqual Z src c g):
    StrongAboveCoverage Z src c g η := by
  intro i ic ie
  obtain ⟨f,Sel,pC,fr,sc,sf,rank,pp,next⟩:=strong_source_good_rank Z src
    real ord xr deg pair so do' old ct ic 1 good
  obtain ⟨prior,fo⟩:=ordered_pair_ob Z pp
  obtain ⟨A,B,E,A0,B0,E0,ar,br,er,ap,bp,ep,ad,bd,ed⟩:=
    strong_source_compare_det Z src real ord xr deg pair
      (ob_trans_l Z prior so) (ob_trans_l Z prior do') (ob_trans_l Z prior old)
      next space ct fo (ob_trans_l Z prior go)
  have nb : ¬StrongStageLarge Z src c B:=fun yes=>min i ie ⟨f,fr,B,rank,br,yes⟩
  have ne : ¬StrongStageLarge Z src c E:=no i f E fr rank er
  have al:=strong_source_above_large Z src ct fr rank gf ar br er ap bp ep ad bd ed nb ne
  exact ⟨f,Sel,A,fr,sc,sf,rank,ar,al⟩

end
#print axioms strong_source_min_coverage
end UltimateL.RouteCol.LCFD
