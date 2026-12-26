import ColumnLCFDStrongSourceReaders
import ColumnLCFDGXRankedIntersect
namespace UltimateL.RouteCol.LCFD
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.Intro.RankMarker
open UltimateL.Intro.WeakCollapse UltimateL.HODSeat.RelativeDegree
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
section
variable {q p S w d T0:M.Domain}
local notation "L" => hb_model_l Z q
local notation "W" => hb_model_zf_l Z q
local notation "C" => hb_model_zfc_l Z q
local notation "I0" => kp_pair_l (ZF.modelsKP W)
variable (src:LocalStrongSource Z q p S w d T0)

/-- The old common-point proof works in the very same stamped run
used for proxy tuple reflection. No second run or alternate clock is used. -/
theorem source_gx_counted_intersection {c Y:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ)
    (yf:(hb_model_l Z q).IsSetFunction I0 Y)
    (total:∀i,(hb_model_l Z q).mem i src.v→∃A,Rd_entry_d i A Y)
    (large:∀i A,(hb_model_l Z q).mem i src.v→Rd_entry_d i A Y→
      LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o A):
    ∃i,(hb_model_l Z q).mem i src.T.len∧∀n B,(hb_model_l Z q).mem n src.v→Rd_entry_d n B Y→(hb_model_l Z q).mem i B:=by
  exact gx_countably_intersects C src.T src.real src.prod src.inj src.packet src.arith src.zw src.ow src.ne ct
    src.trueReal (src.trueQuery c ct) src.finite src.num
    (strong_deck_instruction_old W src.pad counted_child_formula counted_child_closed
      (src.instrs (parameter_deck_formula counted_child_formula counted_child_closed) (parameter_deck_closed counted_child_formula counted_child_closed) (by simp [strong_tests])))
    yf total large

set_option maxHeartbeats 8000000 in
theorem source_gx_ranked_intersection {R x p':M.Domain}
    (real:Baire_d I w R) (ord:∀a,M.mem a S→M.IsOrdinal a)
    (xr:M.mem x R) (deg:RelDegree R S x d) (pair:KPair_d M q S x)
    (so:Ob_d p' S) (do':Ob_d p' d) (old:Ob_d p' p)
    (good:Good 1 S w d T0 p') (space:Fseq_space_d I w w T0)
    {c γ Y:(hb_model_l Z q).Domain}
    (ct:(hb_model_l Z q).mem c src.θ) (γκ:(hb_model_l Z q).mem γ src.T.κ)
    (yf:(hb_model_l Z q).IsSetFunction I0 Y)
    (total:∀i,(hb_model_l Z q).mem i γ→∃A,Rd_entry_d i A Y)
    (large:∀i A,(hb_model_l Z q).mem i γ→Rd_entry_d i A Y→
      LCGXLarge C src.v src.B src.Ar src.J src.T.Q src.T.H c src.T.len src.Tfin src.z src.o A)
    (Yo:Ob_d p' Y.val):
    ∃i,(hb_model_l Z q).mem i src.T.len∧∀n B,(hb_model_l Z q).mem n γ→Rd_entry_d n B Y→(hb_model_l Z q).mem i B:=by
  have lift {v:M.Domain} (h:Ob_d p v):Ob_d p' v:=ob_trans_l Z old h
  have co:=strong_source_ordinal_od Z (q:=q) (p':=p') (src.hart.1.mem ct)
  have γo:=strong_source_ordinal_od Z (q:=q) (p':=p') ((src.hart.1.mem src.T.kθ).mem γκ)
  have od:∀i:Fin 16,Ob_d p' ([src.v,src.B,src.Ar,src.J,src.T.Q,src.T.H,c,src.T.len,src.Tfin,src.idx,src.z,src.o,src.T.κ,src.Gc,γ,Y].get i).val:=
    Fin.cases (lift src.vo) (Fin.cases (lift src.bo) (Fin.cases (lift src.aro) (Fin.cases (lift src.jo)
    (Fin.cases (lift src.qo) (Fin.cases (lift src.ho) (Fin.cases co (Fin.cases (lift src.lenO)
    (Fin.cases (lift src.to') (Fin.cases (lift src.io) (Fin.cases (lift src.zo) (Fin.cases (lift src.oo)
    (Fin.cases (lift src.κO) (Fin.cases (lift src.gcO) (Fin.cases γo (Fin.cases Yo (fun i=>i.elim0))))))))))))))))
  obtain ⟨Atest,e0,target,er,safe,hits⟩:=local_gx_ranked_code Z real ord xr deg pair so do' good space src.vw src.dd src.tt src.real src.finite src.num src.zw src.ow
    (source_claim_whole Z src ct) od (lift src.ucO) (src.hart.1.mem src.T.kθ) src.ff src.onto src.sc.2.2.1 src.resp src.tags src.prog total large
  exact gx_ranked_intersects C src.T src.real src.prod src.inj src.ctx src.packet src.arith src.zw src.ow src.ne ct er γκ src.finite
    (strong_deck_instruction_old W src.pad ranked_child_formula ranked_child_closed
      (src.instrs (parameter_deck_formula ranked_child_formula ranked_child_closed) (parameter_deck_closed ranked_child_formula ranked_child_closed) (by simp [strong_tests])))
    (strong_deck_normal_old W src.pad gx_cover_formula gx_cover_closed
      (src.normals (parameter_deck_formula gx_cover_formula gx_cover_closed) (parameter_deck_closed gx_cover_formula gx_cover_closed) (by simp [strong_tests])))
    (strong_deck_normal_old W src.pad clock_named_formula clock_named_closed
      (src.normals (parameter_deck_formula clock_named_formula clock_named_closed) (parameter_deck_closed clock_named_formula clock_named_closed) (by simp [strong_tests])))
    src.sc src.ff target safe hits yf
end
#print axioms source_gx_counted_intersection
#print axioms source_gx_ranked_intersection
end UltimateL.RouteCol.LCFD
