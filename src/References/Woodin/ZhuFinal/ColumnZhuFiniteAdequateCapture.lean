import ColumnZhuActualRankTruth
import YesMetaZFC.Model.SetTheory.LevyReflection

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
variable {M : Structure.{0}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 3300000

/-- One ACTUAL finite-reflecting rank together with its original
countable capture, true cofinal evaluated union, and genuine transitive
collapses. The formula list is the specific finite GTG proof list.
There is no assertion that arbitrary internal syntax reflects or that
the selected rank is an inaccessible ZFC model. -/
structure ZhuFiniteAdequateCapture (w η C A : M.Domain) (Φ : List Lr_formula) where
  alpha : M.Domain
  rankCarrier : M.Domain
  rank : V_d I alpha rankCarrier
  limit : M.IsLimitOrdinal alpha
  anchor : M.mem A rankCarrier
  reflects : ∀ q∈Φ,Lr_reflect_d q.2.val rankCarrier
  χ : M.Domain
  H : M.Domain
  X : M.Domain
  c : M.Domain
  R : M.Domain
  d : M.Domain
  T : M.Domain
  reg : M.IsRegularCardinal I χ
  above : M.mem w χ
  hereditary : H_d I χ H
  model : Smem_d I c H R
  sub : Ssub_d I c d H R X T
  elem : Selem_d I w c d
  counted : M.CardinalLessOrEqual I X w
  marker : M.MemberSubset C X
  rankIn : M.mem rankCarrier X
  omegaIn : M.mem w X
  stages : ∀ i,M.mem i w→Nonempty (ZhuCapturedStage CM w η X i ⟨⟨w,omegaIn⟩⟩)
  G : M.Domain
  Gsub : M.MemberSubset G X
  Gread : ∀ a,M.mem a G↔M.mem a X∧ZhuHitStages CM w η X a
  E : M.Domain
  Eread : ∀ y,M.mem y E↔ZhuEvalValue X G y
  XE : M.MemberSubset X E
  EH : M.MemberSubset E H
  witness : ZhuFiniteWitness E H ⟨⟨w,sub.subset _ omegaIn⟩⟩
  W0 : M.Domain
  F0 : M.Domain
  W0tr : M.TransitiveSet W0
  F0iso : Mc_iso_d X W0 F0
  F0read : ∀ x y,Rd_entry_d x y F0↔M.mem x X∧Mc_value_d X x y
  U : M.Domain
  FU : M.Domain
  Utr : M.TransitiveSet U
  FUiso : Mc_iso_d E U FU
  FUread : ∀ x y,Rd_entry_d x y FU↔M.mem x E∧Mc_value_d E x y

theorem zhu_finite_adequate_capture
    {w η L o δ V b C A : M.Domain} (Φ : List Lr_formula)
    (hw : M.IsOmega w) (fn : M.IsSetFunctionFromTo I η w L)
    (woodin : ∀ i δ,Rd_entry_d i δ η→Woodin_d I δ)
    (inc : ∀ i j δ ε,M.SuccessorOf j i→Rd_entry_d i δ η→Rd_entry_d j ε η→M.mem δ ε)
    (empty : ∀ x,¬M.mem x o) (eδ : Rd_entry_d o δ η)
    (rank : V_d I δ V) (condition : Ct_cond_d I w V b)
    (countC : M.CardinalLessOrEqual I C w) :
    ∃ S : ZhuFiniteAdequateCapture CM w η C A Φ,
      M.mem b S.G := by
  obtain ⟨α,D,dr,lim,anchor,ref⟩ := ZF.lr_finite_l I Z Φ A
  obtain ⟨C',cr⟩ := KP.exists_insert (ZF.modelsKP Z) C D
  have cc := ZF.countable_insert_l I Z hw countC cr
  obtain ⟨χ,H,X,c,R,d,T,B,F,reg,above,hH,model,sub,elem,cnt,mark,ηX,bX,FX,tab,hit,wX,stages⟩ :=
    zhu_capture_stages CM hw fn woodin inc empty eδ rank condition cc
  obtain ⟨G,gs,gr,gne,ghit,gdir⟩ := zhu_eval_union CM hw reg above hH model sub elem cnt wX fn woodin stages
  obtain ⟨E,U0,FU0,er,XE,EH,U0tr,FU0iso,wit⟩ :=
    zhu_eval_collapse CM hw reg above hH model sub elem wX gs gne ghit gdir
  have tr := ZF.h_transitive_l I Z hH
  have xext := (selem_sigma1_sub_l I Z hw model sub elem).extensional_l Z.1 tr
  obtain ⟨W0,F0,wt,wi,wread⟩ := mc_collapse_l (ZF.models_kpi_l Z) xext
  have eext := zhu_finite_witness_ext Z.1 tr EH ⟨⟨w,sub.subset _ wX⟩⟩ wit
  obtain ⟨U,FU,ut,ui,uread⟩ := mc_collapse_l (ZF.models_kpi_l Z) eext
  have DX := mark D ((cr D).mpr (.inr rfl))
  let S : ZhuFiniteAdequateCapture CM w η C A Φ := {
    alpha := α, rankCarrier := D, rank := dr, limit := lim, anchor := anchor, reflects := ref
    χ := χ, H := H, X := X, c := c, R := R, d := d, T := T, reg := reg, above := above, hereditary := hH
    model := model, sub := sub, elem := elem, counted := cnt, marker := fun x hx=>mark x ((cr x).mpr (.inl hx))
    rankIn := DX, omegaIn := wX, stages := stages, G := G, Gsub := gs, Gread := gr
    E := E, Eread := er, XE := XE, EH := EH, witness := wit, W0 := W0, F0 := F0, W0tr := wt, F0iso := wi,
    F0read := wread, U := U, FU := FU, Utr := ut, FUiso := ui, FUread := uread }
  obtain ⟨o',ho,ow⟩ := hw.1.1
  have oe := Z.1.eq_of_same_members o o' (fun x=>⟨fun hx=>(empty x hx).elim,fun hx=>(ho x hx).elim⟩)
  have ow' : M.mem o w := oe.symm ▸ ow
  exact ⟨S,(gr b).mpr ⟨bX,⟨o,ow',δ,V,eδ,rank,condition⟩,hit⟩⟩

#print axioms zhu_finite_adequate_capture
end UltimateL.RouteCol
