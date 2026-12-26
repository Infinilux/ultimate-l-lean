import ColumnZhuStableContinuationAbsorb
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}}(Z:M.Models ZF)
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
/-- Exact top forcing/read in ONE genuine continuation generic.
The fixed three parameters are the actual symmetric R*, checked
deck and checked queried real; no arbitrary seed truth is used. -/
theorem zhu_stable_continuation_truth {w η U P L r o a deck u:M.Domain}
    (hw:M.IsOmega w)(empty:∀a,¬M.mem a o)
    (heights:M.IsSetFunctionFromTo J η w U)
    (prod:Fp_product_d Z w η P L)(rp:Rp_name_d Z w η P r)
    {G:M.Domain→Prop}(gen:Generic_d M P L P G)
    (e:FullMap M (extension_l M Z P L P G))
    (ground:∀c,Gval_d M P L P G c (e.map c))
    {R:(extension_l M Z P L P G).Domain}(rv:Qval_d M P L P G r R)
    (pack:KPair_d M a η deck):
    ZhuStableContinuationQuery Z w a u↔
      Formula.satisfies (⟨fun i=>[R,e.map deck,e.map u].get i,fun _=>R⟩:
        Env (extension_l M Z P L P G) 3) zhuStableInnerFormula:=by
  obtain ⟨oP,otop⟩:=prod.empty_top_l Z hw empty
  obtain ⟨q,qg⟩:=gen.inhabited
  have og:=gen.upward q o qg oP (otop q (gen.proper q qg).1)
  obtain ⟨d0,cd,_⟩:=zf_check_l M Z oP deck
  obtain ⟨u0,cu,_⟩:=zf_check_l M Z oP u
  let ρ:Env M 3:=⟨fun i=>[r,d0,u0].get i,fun _=>r⟩
  let σ:Env (extension_l M Z P L P G) 3:=⟨fun i=>[R,e.map deck,e.map u].get i,fun _=>R⟩
  have names i:ρ.bound i=r∨∃a,Check_d M o a (ρ.bound i):=
    Fin.cases (.inl rfl) (Fin.cases (.inr ⟨deck,cd⟩) (Fin.cases (.inr ⟨u,cu⟩) (fun i=>i.elim0))) i
  have vals i:Qval_d M P L P G (ρ.bound i) (σ.bound i):=
    Fin.cases rv (Fin.cases (vp_checked_value Z (prod.order_l Z) gen og e ground cd)
      (Fin.cases (vp_checked_value Z (prod.order_l Z) gen og e ground cu) (fun i=>i.elim0))) i
  exact (zhu_stable_continuation_packet_read Z pack).trans
    ((zhu_stable_continuation_top_read Z hw empty prod rp cd cu).trans
      (rp.top_truth_l Z hw heights.1 prod empty gen zhuStableInnerFormula zhuStableInnerFormula_closed ρ names σ vals))

#print axioms zhu_stable_continuation_truth
end UltimateL.RouteCol
