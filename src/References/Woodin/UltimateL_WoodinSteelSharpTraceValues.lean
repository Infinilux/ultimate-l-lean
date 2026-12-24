import UltimateL_WoodinSteelSharpTraceShorten
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {S : M.Domain} (rangeS : ∀ y, La_d (M:=M) S y ↔ ∃ x, e.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (e.map κ) U)
local_alias "u" => trace_filter W Z e ultra
local_alias "P" => nu_pred_structure_l J u W

include rangeS in
theorem value_down {s : Nu_rep_m J κ} {x y : M.Domain}
    (v : TraceValue (M:=M) S (e.map κ) U (e.map s.graph) x) (yx : M.mem y x) :
    ∃ t : Nu_rep_m J κ, TraceValue (M:=M) S (e.map κ) U (e.map t.graph) y ∧
      (P).mem (nu_pred_class_l J u t) (nu_pred_class_l J u s) := by
  obtain ⟨X,A,L,B,F,tr,words,law,h,sa,sx⟩ := v
  have xb := (h.function.bound_l sx).2
  obtain ⟨a,aa,ax,ay⟩ := (h.equation _ sa x xb sx y (h.transitive x xb y yx)).mp yx
  have va : TraceValue (M:=M) S (e.map κ) U a y := ⟨X,A,L,B,F,tr,words,law,h,aa,ay⟩
  obtain ⟨t,rfl⟩ := value_rep W Z e rangeS va
  exact ⟨t,va,(trace_member_atom W Z e ultra t s).mpr (((law _ _).mp ax).2.2)⟩

include rangeS in
theorem value_up {s : Nu_rep_m J κ} {x : M.Domain}
    (v : TraceValue (M:=M) S (e.map κ) U (e.map s.graph) x) {p : (P).Domain}
    (m : (P).mem p (nu_pred_class_l J u s)) :
    ∃ t : Nu_rep_m J κ, nu_pred_class_l J u t=p ∧
      ∃ y, M.mem y x ∧ TraceValue (M:=M) S (e.map κ) U (e.map t.graph) y := by
  obtain ⟨X,A,L,B,F,tr,words,law,h,sa,sx⟩ := v
  obtain ⟨g,rfl⟩ := Quotient.exists_rep p
  obtain ⟨t,tf,eq⟩ := shorten_native W Z e ultra tr s g (((words _).mp sa).2.1) m
  have ts : (P).mem (nu_pred_class_l J u t) (nu_pred_class_l J u s) := eq ▸ m
  have ta := (words _).mpr ⟨(rangeS _).mpr ⟨_,rfl⟩,tf,native_owned W Z e rangeS t⟩
  obtain ⟨y,yb,ty⟩ := h.function.2.1 _ ta
  exact ⟨t,eq,y,(h.equation _ sa x (h.function.bound_l sx).2 sx y yb).mpr
    ⟨e.map t.graph,ta,(law _ _).mpr ⟨ta,sa,(trace_member_atom W Z e ultra t s).mp ts⟩,ty⟩,
    X,A,L,B,F,tr,words,law,h,ta,ty⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
