import ColumnZhuZeroInitialPrefix
import ColumnZhuSameLiteralRstar

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 6500000
set_option maxRecDepth 5000

/-- A fresh zero-prefix evaluated capture. Original arbitrary old
real markers are included as literal objects, not as an enumeration
of their transitive closures. The exact common R* source and the
genuine old/moved high rank frames are retained together. -/
structure ZhuZeroBaseline (w η C A D P R L:M.Domain) where
  capture : ZhuFiniteAdequateCapture CM w η C A []
  high : ZhuHighRankPair CM capture D
  η0 : M.Domain
  P0 : M.Domain
  R0 : M.Domain
  L0 : M.Domain
  ae : Rd_entry_d η η0 capture.F0
  pe : Rd_entry_d P P0 capture.F0
  re : Rd_entry_d R R0 capture.F0
  le : Rd_entry_d L L0 capture.F0
  ninit : M.Domain
  Hinit : M.Domain
  H : ZhuCommonH CM capture P0 R0 ninit Hinit
  B : ZhuCommonHighBackground CM high.old w η0 P0 R0 L0 H.H
  rs : M.mem (B.B.e B.value) high.moved
  baire : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l high.movedZF))) ⟨w,high.movedw⟩ ⟨B.B.e B.value,rs⟩
  real : ∀y,M.mem y (B.B.e B.value)↔M.mem y high.moved∧Fn0_d w w y

/-- The baseline requires no stationary bad condition. Use the
actual countable-power condition of the EMPTY support in the first
Woodin stage, then the genuine zero-prefix state and actual DC run.
All finite marker parameters are retained in this fresh capture. -/
theorem zhu_zero_baseline
    {w η C A m D P R L HF:M.Domain}
    (hw:M.IsOmega w) (fn:M.IsSetFunctionFromTo I η w L)
    (woodin:∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc:∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (rank:V_d I m D) (above:M.mem w m)
    (reg:M.IsRegularCardinal I m) (strong:M.IsStrongLimitCardinal I m)
    (allbelow:∀i δ,Rd_entry_d i δ η→M.mem δ m)
    (av:M.mem η D) (pv:M.mem P D) (rv:M.mem R D) (lv:M.mem L D)
    (hf:V_d I w HF) (prod:Fp_product_d Z w η P R)
    (countC:M.CardinalLessOrEqual I C w)
    (DC:M.mem D C) (ηC:M.mem η C) (PC:M.mem P C) (RC:M.mem R C) (LC:M.mem L C) (HFC:M.mem HF C):
    Nonempty (ZhuZeroBaseline CM w η C A D P R L):=by
  obtain ⟨o,empty,ow⟩:=hw.1.1
  obtain ⟨δ,_,eδ⟩:=fn.2.2 o ow
  obtain ⟨w0,Vδ,hw0,wδ,regδ,_,rδ,_⟩:=woodin o δ eδ
  have wδ' := (hw0.eq_l Z.1 hw) ▸ wδ
  have oδ:=regδ.isCardinal.1.transitive w wδ' o ow
  obtain ⟨b,cnd,_⟩:=ct_countable_power_l I CM hw regδ.isLimitOrdinal rδ
    (ZF.v_ordinal_mem_l I Z rδ oδ)
  obtain ⟨S,_⟩:=zhu_finite_adequate_capture CM (A:=A) [] hw fn woodin inc empty eδ rδ cnd countC
  obtain ⟨high⟩:=zhu_high_rank_pair CM S hw rank above reg strong (S.marker D DC)
  obtain ⟨η0,_,ae⟩:=S.F0iso.function.2.1 η (S.marker η ηC)
  obtain ⟨P0,_,pe⟩:=S.F0iso.function.2.1 P (S.marker P PC)
  obtain ⟨R0,_,re⟩:=S.F0iso.function.2.1 R (S.marker R RC)
  obtain ⟨L0,_,le⟩:=S.F0iso.function.2.1 L (S.marker L LC)
  obtain ⟨ninit,Hinit,init⟩:=zhu_zero_initial_prefix CM S hw fn woodin inc hf (S.marker HF HFC) prod
  obtain ⟨run⟩:=zhu_prefix_run CM S hw fn woodin inc (S.marker η ηC) hf (S.marker HF HFC) prod pe re init
  obtain ⟨H⟩:=zhu_common_H_of_run CM S hw prod pe re run
  obtain ⟨B,rs,baire,real⟩:=zhu_same_literal_Rstar CM S hw rank above reg strong high allbelow av pv rv lv
    ae pe re le fn woodin inc prod H
  exact ⟨⟨S,high,η0,P0,R0,L0,ae,pe,re,le,ninit,Hinit,H,B,rs,baire,real⟩⟩

#print axioms zhu_zero_baseline
end UltimateL.RouteCol
