import ColumnZhuActualRankMinimum
import ColumnZhuGTGTraceLaw
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
set_option maxHeartbeats 4500000

/-- One finite rank-adequacy environment:
0..17 fixed continuation deck, then U,z,Λ,Pc,Qc,R*,B,V,τ,
trace packet, β,X, inaccessible m, rank carrier D. -/
def zhuWinCertSlots:Fin 13→Fin 30:=fun i=>([18,0,19,20,21,22,9,10,11,7,8,12,13]:List (Fin 30)).get i
def zhuWinTraceSlots:Fin 12→Fin 30:=fun i=>([0,1,2,23,3,4,5,6,24,25,26,14]:List (Fin 30)).get i
def zhuWinLeastSlots:Fin 12→Fin 30:=fun i=>([24,25,3,14,26,27,23,15,16,17,28,29]:List (Fin 30)).get i
def zhuWinPackSlots:Fin 11→Fin 30:=fun i=>([0,1,2,23,7,8,9,10,11,12,13]:List (Fin 30)).get i
def zhuWinTerm (i:Fin 30):Term 32:=.bound ⟨i.val,by omega⟩
noncomputable def zhuWinCert:Formula 1 32:=lr_rel_m zhuGTGCertFormula (.bound 31) (zhuWinTerm ∘ zhuWinCertSlots)
noncomputable def zhuWinTrace:Formula 1 32:=lr_rel_m zhuGTGTraceFormula (.bound 31) (zhuWinTerm ∘ zhuWinTraceSlots)
noncomputable def zhuWinLeast:Formula 1 32:=lr_rel_m (zhuStableLeastFormula zhuCertTraceFormula) (.bound 31)
  (zhuWinTerm ∘ zhuWinLeastSlots)
noncomputable def zhuWinUpperLeast:Formula 1 32:=(zhuStableLeastFormula zhuCertTraceFormula).bind
  (zhuWinTerm ∘ zhuWinLeastSlots)
noncomputable def zhuWinPack:Formula 1 32:=rt_tuple0_m (zhuWinTerm ∘ zhuWinPackSlots) (.bound 27)
theorem zhuWinCert_closed:zhuWinCert.FreeClosed:=lr_rel_closed_l _ zhuGTGCertFormula_closed _ _ rfl (fun _=>rfl)
theorem zhuWinTrace_closed:zhuWinTrace.FreeClosed:=lr_rel_closed_l _ zhuGTGTraceFormula_closed _ _ rfl (fun _=>rfl)
theorem zhuWinLeast_closed:zhuWinLeast.FreeClosed:=lr_rel_closed_l _ (zhuStableLeastFormula_closed _ zhuCertTraceFormula_closed)
  _ _ rfl (fun _=>rfl)
theorem zhuWinUpperLeast_closed:zhuWinUpperLeast.FreeClosed:=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun _=>rfl) _).mpr
    (zhuStableLeastFormula_closed _ zhuCertTraceFormula_closed)
theorem zhuWinPack_closed:zhuWinPack.FreeClosed:=rt_tuple0_closed_l _ _ (fun _=>rfl) rfl

variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- Exact literal relativized truth for a native rank membership
code. This works without any elementary rank hypothesis. -/
theorem zhu_win_relative_read {c R:M.Domain}(ρ:Env M 32)(s:Smem_d I c (ρ.bound 31) R)
    (tr:M.TransitiveSet (ρ.bound 31))
    (pins:∀i:Fin 30,M.mem (ρ.bound ⟨i.val,by omega⟩) (ρ.bound 31))
    {n:Nat}(φ:Formula 1 n)(closed:φ.FreeClosed)(slots:Fin n→Fin 30):
    Formula.satisfies ρ (lr_rel_m φ (.bound 31) (zhuWinTerm ∘ slots))↔
    Formula.satisfies (⟨fun i=>⟨ρ.bound ⟨(slots i).val,by omega⟩,pins (slots i)⟩,
      fun _=>⟨ρ.bound 0,pins 0⟩⟩:Env (smdl_structure_l I (R:=R) s.1.2.1) n) φ:=by
  let hn:Nonempty {x // M.mem x (ρ.bound 31)}:=⟨⟨ρ.bound 0,pins 0⟩⟩
  let η:Env (rt_model_l (ρ.bound 31) hn) n:=⟨fun i=>⟨ρ.bound ⟨(slots i).val,by omega⟩,pins (slots i)⟩,
    fun _=>⟨ρ.bound 0,pins 0⟩⟩
  exact (sc_relative_sat_l tr hn φ closed η ρ (.bound 31) (zhuWinTerm ∘ slots) rfl (fun _=>rfl)).trans
    (smem_formula_l I s hn φ η)

#print axioms zhu_win_relative_read
end UltimateL.RouteCol
