import ColumnLCFDStrongSourceCompare
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 2500000

section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

/-- At any rank smaller than eta, rank existence and four-large
intersection force Above when Below and Equal are not large and all
three literal comparison payoffs are determined. -/
theorem strong_source_above_large
    {c f i g Above Below Equal A0 B0 E0:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (fr:(hb_model_l Z q).mem f src.B)
    (rank:LCProxyCodeRank C src.D c f i)
    (gf:(hb_model_l Z q).IsSetFunctionFromTo I0 g src.T.κ src.T.κ)
    (ar:LCAboveSet C src.D src.T.H src.T.len src.Clock f g Above)
    (br:LCBelowSet C src.D src.T.H src.T.len src.Clock f g Below)
    (er:LCEqualSet C src.D src.T.H src.T.len src.Clock f g Equal)
    (ap:LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len Above A0)
    (bp:LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len Below B0)
    (ep:LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len Equal E0)
    (ad:Det_d I0 src.v src.B src.Tfin A0) (bd:Det_d I0 src.v src.B src.Tfin B0) (ed:Det_d I0 src.v src.B src.Tfin E0)
    (nb:¬StrongStageLarge Z src c Below) (ne:¬StrongStageLarge Z src c Equal):
    StrongStageLarge Z src c Above := by
  obtain ⟨Rank,lr,rankRead⟩:=strong_source_rank_large Z src ct fr rank
  have hZF : (hb_model_l Z q).Models ZF := W
  have hKP := ZF.modelsKP hZF
  obtainₛ Ac,ac:=⟪j∈src.T.len | j∉Above⟫
  obtainₛ Bc,bc:=⟪j∈src.T.len | j∉Below⟫
  obtainₛ Ec,ec:=⟪j∈src.T.len | j∉Equal⟫
  have la := gx_determined_large C (z:=src.z) (o:=src.o) (fun j h=>((ar j).mp h).1) ac ap ad
  have lb := (gx_determined_large C (z:=src.z) (o:=src.o) (fun j h=>((br j).mp h).1) bc bp bd).resolve_left nb
  have le := (gx_determined_large C (z:=src.z) (o:=src.o) (fun j h=>((er j).mp h).1) ec ep ed).resolve_left ne
  rcases la with yes|no
  · exact yes
  obtain ⟨j,jj,jr,ja,jb,je⟩:=strong_source_four Z src ct lr no lb le
  obtain ⟨s⟩:=src.T.stage j jj
  obtain ⟨β,βs,βκ,rb⟩:=rankRead j jr s
  obtain ⟨v,vκ,av⟩:=gf.2.2 s.a s.aκ
  have oc:=src.T.oθ.mem src.T.kθ
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) (oc.mem βκ) (oc.mem vκ) with eq|lt|gt
  · exact (((ec j).mp je).2 ((equal_set_stage_read C src.T src.clockInj src.clockSpec jj s er).mpr ⟨β,v,rb,av,eq⟩)).elim
  · exact (((ac j).mp ja).2 ((above_set_stage_read C src.T src.clockInj src.clockSpec jj s ar).mpr ⟨β,v,rb,av,lt⟩)).elim
  · exact (((bc j).mp jb).2 ((below_set_stage_read C src.T src.clockInj src.clockSpec jj s br).mpr ⟨β,v,rb,av,gt⟩)).elim

/-- Transfer a large Below witness to a different genuine code of the
same top rank; no uniform selection of witnesses from that rank. -/
theorem strong_source_below_transfer
    {c f g i h Below Below' P:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (fr:(hb_model_l Z q).mem f src.B) (gr:(hb_model_l Z q).mem g src.B)
    (rf:LCProxyCodeRank C src.D c f i) (rg:LCProxyCodeRank C src.D c g i)
    (br:LCBelowSet C src.D src.T.H src.T.len src.Clock f h Below)
    (br':LCBelowSet C src.D src.T.H src.T.len src.Clock g h Below')
    (lb:StrongStageLarge Z src c Below)
    (pay:LCGXPayoff W src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len Below' P)
    (det:Det_d I0 src.v src.B src.Tfin P):
    StrongStageLarge Z src c Below' := by
  obtain ⟨E,le,read⟩:=strong_source_equal_large Z src ct fr gr rf rg
  have hZF : (hb_model_l Z q).Models ZF := W
  have hKP := ZF.modelsKP hZF
  obtainₛ Bc,bc:=⟪j∈src.T.len | j∉Below'⟫
  rcases gx_determined_large C (z:=src.z) (o:=src.o) (fun j h=>((br' j).mp h).1) bc pay det with yes|no
  · exact yes
  obtain ⟨j,jj,je,jb,jc,_⟩:=strong_source_four Z src ct le lb no no
  obtain ⟨s⟩:=src.T.stage j jj
  obtain ⟨β,rb,rb'⟩:=read j je s
  obtain ⟨β',val,rf',av,lt⟩:=(below_set_stage_read C src.T src.clockInj src.clockSpec jj s br).mp jb
  obtain rfl:=strong_source_rank_unique Z src s.cθ rb rf'
  exact (((bc j).mp jc).2 ((below_set_stage_read C src.T src.clockInj src.clockSpec jj s br').mpr ⟨β,val,rb',av,lt⟩)).elim

end

#print axioms strong_source_above_large
#print axioms strong_source_below_transfer
end UltimateL.RouteCol.LCFD
