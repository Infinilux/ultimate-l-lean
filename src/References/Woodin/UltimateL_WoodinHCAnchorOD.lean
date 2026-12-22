import UltimateL_WoodinHCAnchorODSyntax
import UltimateL_WoodinHCValueTransport

/-! Choose the real's raw name and its well-formed chart in the same
HC existential query as the raw ordinal-definition sentence. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive Internal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

section Down
variable {N : Structure.{v}} {W : N.Models ZF}
variable {p : GhNameQueryData W} {q : GhNameQueryData Z} {e : FullMap N M}
    (c : GhHcComparison p q e)
include c

set_option maxHeartbeats 250000 in
/-- Choose the lower real-name chart and the ordinal-definition
witness together, and prove the selected row collapses to the same
actual x. The upper arbitrary raw name is not a lower parameter. -/
theorem gh_fixed_real_od_name_down {T H x i : N.Domain} {Y F : M.Domain}
    (tr : N.TransitiveSet T) (hH : p.HC H) (hH' : q.HC (e.map H))
    (hF : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP W)) H p.ω T)
    (hO : N.IsSetSurjectiveOnto (kp_pair_l (ZF.modelsKP W)) H p.ω T)
    (ix : Rd_entry_d i x H)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) p.ω p.f p.g)
    (choice : Rcc_d I q.ω q.R) (upperContains : M.MemberSubset (e.map T) Y)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y))
    (a' : q.raw.Domain) (ax : Rd_entry_d a'.val (e.map x) F)
    (od : RawDefinedAt Z (P := q.P) q.hne a') :
    ∃ a : p.raw.Domain, RawDefinedAt W (P := p.P) p.hne a ∧
      ∀ Y' F' y, Wc_map_d p.R p.P Y' F' → Rd_entry_d a.val y F' → y = x := by
  have idx' : Kc_index_d I q.ω q.f q.g :=
    c.omega ▸ c.fst ▸ c.snd ▸ idx.image_l W Z e.map e.inj e.full p.real.1
  have Hup : M.IsSetFunctionFromTo I (e.map H) q.ω (e.map T) :=
    c.omega ▸ image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z))
      e.map e.inj e.full hF
  have Honto : M.IsSetSurjectiveOnto I (e.map H) q.ω (e.map T) := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := (e.full T y).mp hy
    obtain ⟨j,jw,jt⟩ := hO t ht
    exact ⟨e.map j,c.omega ▸ e.mem.mpr jw,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 j t H).mp jt⟩
  have iω := hF.input_mem_of_pairMember ix
  have iω' : M.mem (e.map i) q.ω := c.omega ▸ e.mem.mpr iω
  have ix' := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i x H).mp ix
  obtain ⟨C',chart',values⟩ := gh_counted_chart_in_source Z choice
    (image_transitive_l e.map e.full tr) upperContains Hup Honto wf edge
  obtain ⟨b,bR,ib⟩ := chart'.names.2.2 (e.map i) iω'
  obtain ⟨φ,cl,test⟩ := (rawDefinedAt_iff_some_hc_sentence Z q.hne a').mp od
  let b' : q.raw.Domain := ⟨b,bR⟩
  have bx : Rd_entry_d b (e.map x) F := values (e.map i) (e.map x) b ix' ib
  have bTest := (gh_formula_same_named_value Z (D := q.R) (P := q.P) (Y := Y) (F := F) (x := e.map x) q.hne wf
    (gh_forward_congr Z wf edge)
    a' b' ax bx (gh_raw_od_m φ)).mp test
  have out := (hc_anchor_ord_at_truth Z q iω' hH' Hup Honto idx' φ cl).mpr ⟨C',chart',b',ib,bTest⟩
  let v : Fin 5 → N.Domain := fun j => [p.ω,p.f,p.g,H,i].get j
  have own : ∀ j, p.HC (v j) := Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH
    (Fin.cases hH (Fin.cases (p.trans _ p.wH _ iω) (fun j => j.elim0)))))
  have eq : e.map ∘ v = (fun j : Fin 5 => [q.ω,q.f,q.g,e.map H,e.map i].get j) :=
    funext (Fin.cases c.omega (Fin.cases c.fst (Fin.cases c.snd
      (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))))
  have comp := c.elem (hc_anchor_ord_at_m φ cl) v own
  rw [eq] at comp
  obtain ⟨C,chart,a,ia,hφ⟩ := (hc_anchor_ord_at_truth W p iω hH hF hO idx φ cl).mp (comp.mpr out)
  refine ⟨a,(rawDefinedAt_iff_some_hc_sentence W p.hne a).mpr ⟨φ,cl,hφ⟩,?_⟩
  intro Y' F' y hL ay
  exact gh_counted_chart_fixed W (ω := p.ω) (D := p.R) (P := p.P) (T := T) (H := H) (C := C)
    (Y := Y') (F := F') (i := i) (s := x) (a := a.val) (y := y)
    tr chart hL (gh_hc_congr_down c wf edge) ix ia ay

end Down

#print axioms gh_fixed_real_od_name_down
end UltimateL.Intro.RankMarker
