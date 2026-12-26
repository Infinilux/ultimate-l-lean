import ColumnZhuRankWindowCountable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5500000
set_option maxRecDepth 5000

set_predicate ZhuRankWindowHeight / zhuRankWindowHeight_m (w m D) in M using Z,I,Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(w)∧w∈m∧Formula.satisfies_isRegularCardinal_iff(m)∧
    Formula.satisfies_isStrongLimitCardinal_iff(m)∧v_sat_l(m,D)⟫

variable (CM:M.Models ZFC)
local_alias "WZ" => ZFC.models_zf_l CM
local_alias "J" => kp_pair_l (ZF.modelsKP WZ)

/-- Exact fixed stable source rank adequacy in an ARBITRARY actual
ZFC ground. The countable auxiliary model is used only to prove this
finite implication by elementary environment invariance: the actual
conclusion concerns the ORIGINAL rank V_m and exactly β0, X0.
No countable model, arbitrary new trace or reflection of all formulas
is postulated in the output. -/
theorem zhu_rank_window_adequacy (ρ:Env M 32)
    (hw:M.IsOmega (ρ.bound 0))(wm:M.mem (ρ.bound 0) (ρ.bound 30))
    (reg:M.IsRegularCardinal J (ρ.bound 30))(str:M.IsStrongLimitCardinal J (ρ.bound 30))
    (rank:V_d J (ρ.bound 30) (ρ.bound 31))
    (pins:∀i:Fin 30,M.mem (ρ.bound ⟨i.val,by omega⟩) (ρ.bound 31))
    (hc:Formula.satisfies ρ zhuWinCert)(ht:Formula.satisfies ρ zhuWinTrace)
    (hp:Formula.satisfies ρ zhuWinPack)(hl:Formula.satisfies ρ zhuWinUpperLeast):
    Formula.satisfies ρ zhuWinLeast:=by
  obtain ⟨N,hE,theory,η,tr,f,hf⟩:=FirstOrderSemantics.countable_env_l M WZ.1 ρ
  let C:N.Models ZFC:=(theory ZFC).mpr CM
  let NZ:=ZFC.models_zf_l C
  have h0:Formula.satisfies ρ (zhuRankWindowHeight_m (.bound 0) (.bound 30) (.bound 31)):=
    (zhuRankWindowHeight_sat_l WZ ρ ..).mpr ⟨hw,wm,reg,str,rank⟩
  have h1:Formula.satisfies η (zhuRankWindowHeight_m (.bound 0) (.bound 30) (.bound 31)):=
    (tr _ (zhuRankWindowHeight_m_freeClosed _ _ _ rfl rfl rfl)).mp h0
  obtain ⟨hw',wm',reg',str',rank'⟩:=(zhuRankWindowHeight_sat_l NZ η ..).mp h1
  have ps (i:Fin 30):N.mem (η.bound ⟨i.val,by omega⟩) (η.bound 31):=by
    let φ:Formula 1 32:=.mem (.bound ⟨i.val,by omega⟩) (.bound 31)
    have cl:φ.FreeClosed:=⟨rfl,rfl⟩
    exact (Formula.satisfies_mem_iff η (.bound ⟨i.val,by omega⟩) (.bound 31)).mp
      ((tr φ cl).mp
        ((Formula.satisfies_mem_iff ρ (.bound ⟨i.val,by omega⟩) (.bound 31)).mpr (pins i)))
  have out:=zhu_rank_window_countable C η ⟨f,hf⟩ hw' wm' reg' str' rank' ps
    ((tr _ zhuWinCert_closed).mp hc) ((tr _ zhuWinTrace_closed).mp ht)
    ((tr _ zhuWinPack_closed).mp hp) ((tr _ zhuWinUpperLeast_closed).mp hl)
  exact (tr _ zhuWinLeast_closed).mpr out
#print axioms zhu_rank_window_adequacy
end UltimateL.RouteCol
