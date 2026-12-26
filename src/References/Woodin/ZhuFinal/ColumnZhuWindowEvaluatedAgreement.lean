import ColumnZhuWindowAgreement
import ColumnZhuHighLiteralPins

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4000000
variable {w η C A:M.Domain} {Φ:List Lr_formula}

/-- The fixed outer continuation in the original high rank and its
actual old hull agree at captured pins, by relativization to the true
marked rank, not by a full ordinal identity. -/
theorem ZhuHighRankPair.old_query
    (S:ZhuFiniteAdequateCapture CM w η C A Φ) (hw:M.IsOmega w)
    {D:M.Domain} (dt:M.TransitiveSet D) (P:ZhuHighRankPair CM S D)
    {n} (φ:Formula 1 n) (cl:φ.FreeClosed)
    (dn:Nonempty {x // M.mem x D}) (ρ:Env (rt_model_l D dn) n)
    (ζ:Env (rt_model_l P.old ⟨⟨w,P.oldw⟩⟩) n)
    (pins:∀i,Rd_entry_d (ρ.bound i).val (ζ.bound i).val S.F0):
    Formula.satisfies ρ φ↔Formula.satisfies ζ φ :=
  (zhu_actual_ground_rank_truth CM hw (ZF.h_transitive_l I Z S.hereditary)
    S.model S.sub S.elem ⟨⟨w,S.omegaIn⟩⟩ S.W0tr S.F0iso dt P.oldEdge dn
    ⟨⟨w,P.oldw⟩⟩ φ cl ρ ζ pins).2

/-- Actual evaluated GTG comparison for ONE original real gives the
original window's outer/inner equivalence at that real. The two
different collapses are used only on their respective fixed formulas. -/
theorem zhu_window_agreement_at
    (S:ZhuFiniteAdequateCapture CM w η C A Φ) (hw:M.IsOmega w)
    {D:M.Domain} (dt:M.TransitiveSet D) (P:ZhuHighRankPair CM S D)
    (dn:Nonempty {x // M.mem x D})
    (ρ:Env (rt_model_l D dn) 4) (τ:Env (rt_model_l D dn) 3)
    (ρ0:Env (rt_model_l P.old ⟨⟨w,P.oldw⟩⟩) 4)
    (τ1:Env (rt_model_l P.moved ⟨⟨w,P.movedw⟩⟩) 3)
    (oldPins:∀i,Rd_entry_d (ρ.bound i).val (ρ0.bound i).val S.F0)
    (movedPins:∀i,Rd_entry_d (τ.bound i).val (τ1.bound i).val S.FU)
    (gtg:Formula.satisfies ρ0 zhuStableContinuationFormula↔Formula.satisfies τ1 zhuStableInnerFormula):
    Formula.satisfies ρ zhuStableContinuationFormula↔Formula.satisfies τ zhuStableInnerFormula :=
  (P.old_query CM S hw dt zhuStableContinuationFormula zhuStableContinuationFormula_closed dn ρ ρ0 oldPins).trans
    (gtg.trans (P.moved_query CM S hw dt zhuStableInnerFormula zhuStableInnerFormula_closed dn τ τ1 movedPins).symm)

/-- Pull back the already established whole-window law into a bad
evaluated D1. The queried real there need not have belonged to the
original countable capturing hull X. -/
theorem zhu_window_agreement_moved
    (S:ZhuFiniteAdequateCapture CM w η C A Φ) (hw:M.IsOmega w)
    {D:M.Domain} (dt:M.TransitiveSet D) (P:ZhuHighRankPair CM S D)
    (dn:Nonempty {x // M.mem x D})
    (ρ:Env (rt_model_l D dn) 4)
    (ζ:Env (rt_model_l P.moved ⟨⟨w,P.movedw⟩⟩) 4)
    (pins:∀i,Rd_entry_d (ρ.bound i).val (ζ.bound i).val S.FU)
    (truth:Formula.satisfies ρ zhuWindowAgreementFormula):
    ∀u,Fn0_d (ζ.bound 0) (ζ.bound 0) u→
      (ZhuStableContinuationQuery (ZFC.models_zf_l P.movedZF) (ζ.bound 0) (ζ.bound 1) u↔
        Formula.satisfies (⟨fun i=>[ζ.bound 3,ζ.bound 2,u].get i,ζ.free⟩:
          Env (rt_model_l P.moved ⟨⟨w,P.movedw⟩⟩) 3) zhuStableInnerFormula):=
  (zhu_window_agreement_read (ZFC.models_zf_l P.movedZF) ζ).mp
    ((P.moved_query CM S hw dt zhuWindowAgreementFormula zhuWindowAgreementFormula_closed dn ρ ζ pins).mp truth)

#print axioms ZhuHighRankPair.old_query
#print axioms zhu_window_agreement_at
#print axioms zhu_window_agreement_moved
end UltimateL.RouteCol
