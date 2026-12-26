import ColumnLCFDLeastBelow
import ColumnLCFDProxyEtaUnique
import ColumnLCFDProxyCodingOD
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

def StrongStageLarge (c A:(hb_model_l Z q).Domain) : Prop :=
  LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o A

theorem strong_source_four {c A B E F:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ)
    (lA:StrongStageLarge Z src c A) (lB:StrongStageLarge Z src c B)
    (lE:StrongStageLarge Z src c E) (lF:StrongStageLarge Z src c F) :
    ∃i,(hb_model_l Z q).mem i src.T.len∧(hb_model_l Z q).mem i A∧(hb_model_l Z q).mem i B∧(hb_model_l Z q).mem i E∧(hb_model_l Z q).mem i F := by
  have deck:=strong_deck_instruction_old W src.pad counted_child_formula counted_child_closed
    (src.instrs (parameter_deck_formula counted_child_formula counted_child_closed)
      (parameter_deck_closed counted_child_formula counted_child_closed) (by simp [strong_tests]))
  exact gx_four_intersect C src.T src.real src.prod src.inj src.packet src.arith src.zw src.ow src.ne
    ct src.trueReal (src.trueQuery c ct) src.finite src.num deck lA lB lE lF

theorem strong_source_rank_large {c f i:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ) (fr:(hb_model_l Z q).mem f src.B)
    (rank:LCProxyCodeRank C src.D c f i) :
    ∃B,StrongStageLarge Z src c B∧∀j,(hb_model_l Z q).mem j B→
      ∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ j,
        ∃β,(hb_model_l Z q).mem β s.c∧(hb_model_l Z q).mem β src.T.κ∧LCProxyCodeRank C src.D s.c f β := by
  obtain ⟨B,_,large,read⟩:=gx_proxy_rank_large C src.T src.real src.prod src.inj ct fr rank src.finite
    (z:=src.z) (o:=src.o) (src.normals proxy_rank_exists_formula proxy_rank_exists_closed (by simp [strong_tests]))
  exact ⟨B,large,read⟩

theorem strong_source_rank_unique {c f i j:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ)
    (r:LCProxyCodeRank C src.D c f i) (r':LCProxyCodeRank C src.D c f j) : i=j :=
  proxy_code_rank_unique_native C src.real src.finite src.af src.rows src.pad src.packet src.md
    src.topSub src.topNonempty ct r r'

/-- Equal true top ranks transfer together, using one actual reflected
query. The tag real is generated as the all-zero function. -/
theorem strong_source_equal_large {c f g i:(hb_model_l Z q).Domain} (ct:(hb_model_l Z q).mem c src.θ)
    (fr:(hb_model_l Z q).mem f src.B) (gr:(hb_model_l Z q).mem g src.B)
    (r:LCProxyCodeRank C src.D c f i) (r':LCProxyCodeRank C src.D c g i) :
    ∃B,StrongStageLarge Z src c B∧∀j,(hb_model_l Z q).mem j B→
      ∀s:StampedStage C src.T.Q src.θ src.B src.T.P src.T.F src.T.H src.T.len src.T.κ j,
        ∃β,LCProxyCodeRank C src.D s.c f β∧LCProxyCodeRank C src.D s.c g β := by
  obtain ⟨k,kf,kr⟩:=ZF.exists_constantFunction W I0 (source:=src.v) src.zw
  have kb:(hb_model_l Z q).mem k src.B:=(src.real.2 k).mpr kf
  have zz:Rd_entry_d src.z src.z k:=(kr ..).mpr ⟨src.zw,rfl⟩
  obtain ⟨B,_,large,read⟩:=gx_proxy_pair_large C src.T src.real src.prod src.inj src.pad src.packet src.arith
    ct fr gr kb r r' (.inl ⟨zz,rfl⟩) src.finite
    (src.normals proxy_rank_less_formula proxy_rank_less_closed (by simp [strong_tests]))
  refine ⟨B,large,fun j jb s=>?_⟩
  obtain ⟨β,β',rb,rb',cmp⟩:=read j jb s
  rcases cmp with ⟨_,eq⟩|⟨zo,_⟩
  · exact ⟨β,rb,eq.symm ▸ rb'⟩
  · exact (src.ne (kf.1.2 src.z src.z src.o zz zo)).elim

end

#print axioms strong_source_four
#print axioms strong_source_rank_large
#print axioms strong_source_equal_large
end UltimateL.RouteCol.LCFD
