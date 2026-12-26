import ColumnZhuActualLowStage
import ColumnZhuCollapsedInaccessible

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000
variable {w η C A : M.Domain} {Φ : List Lr_formula}

/-- The old ground and evaluated images of one genuinely inaccessible
rank containing the fixed high packet.  Both are actual transitive ZFC
models.  The same rank set is marked in the original capture. -/
structure ZhuHighRankPair (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (D : M.Domain) where
  old : M.Domain
  moved : M.Domain
  oldEdge : Rd_entry_d D old S.F0
  movedEdge : Rd_entry_d D moved S.FU
  oldtr : M.TransitiveSet old
  movedtr : M.TransitiveSet moved
  oldw : M.mem w old
  movedw : M.mem w moved
  oldZF : (rt_model_l old ⟨⟨w,oldw⟩⟩).Models ZFC
  movedZF : (rt_model_l moved ⟨⟨w,movedw⟩⟩).Models ZFC

theorem zhu_high_rank_pair (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (hw : M.IsOmega w) {m D : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (reg : M.IsRegularCardinal I m)
    (strong : M.IsStrongLimitCardinal I m) (DX : M.mem D S.X) :
    Nonempty (ZhuHighRankPair CM S D) := by
  let hn : Nonempty {x // M.mem x S.H} := ⟨⟨w,S.sub.subset _ S.omegaIn⟩⟩
  let xn : Nonempty {x // M.mem x S.X} := ⟨⟨w,S.omegaIn⟩⟩
  let en : Nonempty {x // M.mem x S.E} := ⟨⟨w,S.XE _ S.omegaIn⟩⟩
  have htr := ZF.h_transitive_l I Z S.hereditary
  obtain ⟨D0,_,d0⟩ := S.F0iso.function.2.1 D DX
  obtain ⟨D1,_,d1⟩ := S.FUiso.function.2.1 D (S.XE _ DX)
  obtain ⟨w0,_,e0⟩ := S.F0iso.function.2.1 w S.omegaIn
  obtain ⟨w1,_,e1⟩ := S.FUiso.function.2.1 w (S.XE _ S.omegaIn)
  have ws : M.MemberSubset w S.X := fun n nw=>
    mh_natural_mem_l CM hw S.reg S.above S.hereditary S.model S.sub S.elem nw
  have eq0 := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z)) ws
    (fun _ h=>h) ((S.F0read w w0).mp e0).2
  have eq1 := mc_fixed_subset_l (ZF.models_kpi_l Z) (hw.transitive (ZF.modelsKP Z))
    (fun n nw=>S.XE n (ws n nw)) (fun _ h=>h) ((S.FUread w w1).mp e1).2
  have wD := ZF.v_ordinal_mem_l I Z rank above
  have w0D : M.mem w D0 := eq0.symm ▸ (S.F0iso.member w D w0 D0 e0 d0).mp wD
  have w1D : M.mem w D1 := eq1.symm ▸ (S.FUiso.member w D w1 D1 e1 d1).mp wD
  obtain ⟨t0,Z0⟩ := zhu_ground_inaccessible_zfc CM hw htr S.model S.sub S.elem xn
    S.W0tr S.F0iso above reg strong rank d0 ⟨⟨w,w0D⟩⟩
  obtain ⟨t1,Z1⟩ := zhu_eval_inaccessible_zfc CM hw htr hn en S.EH S.witness
    S.Utr S.FUiso above reg strong rank d1 ⟨⟨w,w1D⟩⟩
  exact ⟨⟨D0,D1,d0,d1,t0,t1,w0D,w1D,Z0,Z1⟩⟩

/-- Any low background over the same captured hull is literally
contained in the moved high rank, including all of its old real
codes.  Countability here is external to the low model and comes
from its actual name table, not from a false ground covering lemma. -/
theorem ZhuHighRankPair.low_background_inside
    (S : ZhuFiniteAdequateCapture CM w η C A Φ)
    (_hw : M.IsOmega w) {m D : M.Domain} (rank : V_d I m D)
    (above : M.mem w m) (card : M.IsCardinal I m)
    (P : ZhuHighRankPair CM S D)
    {i V : M.Domain} {si : ZhuCapturedStage CM w η S.X i ⟨⟨w,S.omegaIn⟩⟩}
    (B : ZhuActualLowStage CM S si V) :
    M.MemberSubset B.data.base.Y P.moved := by
  let J := ZF.modelsKP Z
  have fn := fn0_function_l J B.data.valuation.function
  have sur : M.IsSetSurjectiveOnto I B.data.F B.data.A B.data.base.Y :=
    fun a h=>(B.data.valuation.onto a h).imp fun t th=>⟨th.1,th.2⟩
  have yc := ZFC.surjection_bound_l I CM fn sur
  obtain ⟨g,gi⟩ := B.oldDcount
  obtain ⟨f,fi⟩ := ZF.exists_inclusionInjection Z I B.data.inside
  obtain ⟨k,ki⟩ := ZF.exists_compositionInjection Z I fi gi
  obtain ⟨h,hi⟩ := yc
  have ct := ZF.exists_compositionInjection Z I hi ki
  have yD := ZF.rk_transitive_mem_l I Z B.data.base.Ytr card above ct rank
  intro y hy
  have yE := B.evalE y hy
  obtain ⟨v,_,yv⟩ := S.FUiso.function.2.1 y yE
  have eq := mc_fixed_transitive_l (ZF.models_kpi_l Z) B.data.base.Ytr B.evalE hy ((S.FUread y v).mp yv).2
  exact eq.symm ▸ (S.FUiso.member y D v P.moved yv P.movedEdge).mp
    (v_transitive_l I rank _ yD _ hy)

#print axioms zhu_high_rank_pair
#print axioms ZhuHighRankPair.low_background_inside
end UltimateL.RouteCol
