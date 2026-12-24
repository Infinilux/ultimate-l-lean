import UltimateL_WoodinSteelSharpWholeTrace
import UltimateL_WoodinGHScottOrder
/-! Outer well-founded windows of the ultrapower: restrict to functions of
the original relative Jensen class, not all functions of the supermodel.
The Mostowski recursion is a set in the outer universe. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate TraceWords / traceWords_m (S κ X A) in M using K :=
  ⟪∀ f, f ∈ A ↔ la_sat_l(S,f) ∧ Fn0_d(κ,X,f) ∧ ∃ Y, la_sat_l(S,Y) ∧ Fn0_d(κ,Y,f)⟫

set_predicate TraceValue / traceValue_m (S κ U f x) in M using K, Z.1 :=
  ⟪∃ X A L B F, (∀ y ∈ X, y ⊆ X) ∧ TraceWords(S,κ,X,A) ∧ GhNuOrder(A,U,L) ∧
    wc_map_sat_l(A,L,B,F) ∧ f ∈ A ∧ rd_entry0_sat_l(f,x,F)⟫

theorem trace_window_wf {w S κ X A U L : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (dc : Dc_d I w) (ultra : Maximal_d (ℳ:=M) κ U) (cc : Ed_complete_d κ κ U)
    (words : TraceWords (M:=M) S κ X A) (law : GhNuOrder (M:=M) A U L) :
    Wf_rel_d A L := by
  obtain ⟨A',space⟩ := ZF.exists_functionSpace Z I κ X
  obtainₛ L',_lr,law' := ⟪f,g ∈ A' | GhNuMem(U,f,g)⟫ using I
  have w' := (rq_words_l Z).mpr space
  have wf := gh_nu_wf Z hw wk dc ultra cc w' law'
  have sub : M.MemberSubset A A' := fun f hf => (w' f).mpr (((words f).mp hf).2.1)
  intro B ba ne
  obtain ⟨f,fb,min⟩ := wf B (fun g gb => sub _ (ba g gb)) ne
  exact ⟨f,fb,fun g gb gf => min g gb ((law' g f).mpr ⟨sub _ (ba g gb),sub _ (ba f fb),((law g f).mp gf).2.2⟩)⟩

theorem trace_window_value {w S κ U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (dc : Dc_d I w) (ultra : Maximal_d (ℳ:=M) κ U) (cc : Ed_complete_d κ κ U)
    (s : Nu_rep_m I κ) (legal : La_d (M:=M) S s.graph) (owned : ∃ Y, La_d (M:=M) S Y ∧ Fn0_d κ Y s.graph) :
    ∃ x, TraceValue (M:=M) S κ U s.graph x := by
  obtain ⟨V,ran⟩ := ZF.exists_range_of_setFunction Z I s.function s.domain
  obtain ⟨X,tc⟩ := ZF.tc_exists_l I Z V
  have sf : M.IsSetFunctionFromTo I s.graph κ X :=
    ⟨s.function,s.domain,fun i ik => (s.total_l I ik).imp fun y iy => ⟨tc.1 V tc.2.1 y ((ran y).mpr ⟨i,iy⟩),iy⟩⟩
  obtain ⟨A',space⟩ := ZF.exists_functionSpace Z I κ X
  obtainₛ A,aw := ⟪f ∈ A' | la_sat_l(S,f) ∧ ∃ Y, la_sat_l(S,Y) ∧ Fn0_d(κ,Y,f)⟫
  have words : TraceWords (M:=M) S κ X A := fun f => (aw f).trans <| by
    rw [(rq_words_l Z).mpr space f]; exact ⟨fun h => ⟨h.2.1,h.1,h.2.2⟩,fun h => ⟨h.2.1,h.1,h.2.2⟩⟩
  obtainₛ L,_lr,law := ⟪f,g ∈ A | GhNuMem(U,f,g)⟫ using I
  obtain ⟨B,F,collapse⟩ := wc_map_exists_l Z (trace_window_wf Z hw wk dc ultra cc words law)
  have sa := (words s.graph).mpr ⟨legal,fn0_of_function_l K sf,owned⟩
  obtain ⟨x,_,fx⟩ := collapse.function.2.1 _ sa
  exact ⟨x,X,A,L,B,F,tc.1,words,law,collapse,sa,fx⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
