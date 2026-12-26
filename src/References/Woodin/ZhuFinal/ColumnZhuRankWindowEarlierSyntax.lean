import ColumnZhuActualRankEarlier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing

def zhuWinEarlierSlots:Fin 8→Fin 30:=fun i=>([24,25,3,14,26,27,3,3]:List (Fin 30)).get i
noncomputable def zhuWinEarlier:Formula 1 32:=lr_rel_m (zhuStableForceFormula zhuEarlierTraceFormula)
  (.bound 31) (zhuWinTerm ∘ zhuWinEarlierSlots)
noncomputable def zhuWinUpperEarlier:Formula 1 32:=(zhuStableForceFormula zhuEarlierTraceFormula).bind
  (zhuWinTerm ∘ zhuWinEarlierSlots)
theorem zhuWinEarlier_closed:zhuWinEarlier.FreeClosed:=
  lr_rel_closed_l _ (zhuStableForceFormula_closed _ zhuEarlierTraceFormula_closed) _ _ rfl (fun _=>rfl)
theorem zhuWinUpperEarlier_closed:zhuWinUpperEarlier.FreeClosed:=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _=>rfl) _).mpr
    (zhuStableForceFormula_closed _ zhuEarlierTraceFormula_closed)
end UltimateL.RouteCol
