import UBBooleanTraceInfinity
import YesMetaZFC.SetTheory.Collapse.RelationEvaluationExistence
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate AttrOld / attrOld_m (G a x) in M using Z.1 :=
  ⟪∃ b ∈ a, ∃ V, rd_entry0_sat_l(b,V,G) ∧ x ∈ V⟫

/-- The open player's least fixed-point construction. B is the set
of already lost positions; U records vertices controlled by the
open player. Edges point from a position to a possible next position. -/
set_predicate AttrStep / attrStep_m (F E B U G a C) in M using Z.1 :=
  ⟪∀ x, x ∈ C ↔ x ∈ F ∧ (x ∈ B ∨ AttrOld(G,a,x) ∨
    (x ∈ U ∧ ∃ y ∈ F, rd_entry0_sat_l(x,y,E) ∧ AttrOld(G,a,y)) ∨
    (x ∉ U ∧ ∀ y ∈ F, rd_entry0_sat_l(x,y,E) → AttrOld(G,a,y)))⟫

include Z in
theorem attractor_stages {F E B U H : M.Domain} (oH : M.IsOrdinal H) :
    ∃ P G, M.IsPowerSetOf P F ∧ M.IsSetFunctionFromTo I G H P ∧
      ∀ a C, Rd_entry_d a C G → AttrStep (M:=M) F E B U G a C := by
  obtain ⟨P,pow⟩ := ZF.exists_powerSet Z F
  obtain ⟨R,wf,edge⟩ := wf_membership_l Z H
  let φ : BinarySchema 5 := ⟨closedₛ attrStep_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 4 := ⟨fun i=>[U,B,E,F].get i,fun _=>F⟩
  have sat G a C : φ.denote (ρ.push G) a C ↔ AttrStep (M:=M) F E B U G a C := by
    exact attrStep_sat_l Z Z (((ρ.push G).push a).push C) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  have ht a G (aH : M.mem a H) (fn : M.IsSetFunction I G)
      (ready : ∀ b, M.mem b H → Rd_entry_d b a R → ∃ d, M.mem d P ∧ Rd_entry_d b d G) :
      ∃ C, M.mem C P ∧ φ.denote (ρ.push G) a C := by
    obtainₛ C,cut := ⟪x ∈ F | x ∈ B ∨ AttrOld(G,a,x) ∨
      (x ∈ U ∧ ∃ y ∈ F, rd_entry0_sat_l(x,y,E) ∧ AttrOld(G,a,y)) ∨
      (x ∉ U ∧ ∀ y ∈ F, rd_entry0_sat_l(x,y,E) → AttrOld(G,a,y))⟫
    exact ⟨C,(pow C).mpr (fun x xc=>((cut x).mp xc).1),(sat G a C).mpr cut⟩
  have hu a G D C C' (aH : M.mem a H) (fg : M.IsSetFunction I G) (fd : M.IsSetFunction I D)
      (agree : ∀ b v, M.mem b H → Rd_entry_d b a R → (Rd_entry_d b v G ↔ Rd_entry_d b v D))
      (hc : φ.denote (ρ.push G) a C) (hd : φ.denote (ρ.push D) a C') : C=C' := by
    have old x : AttrOld (M:=M) G a x ↔ AttrOld (M:=M) D a x := by
      refine exists_congr fun b=>and_congr_right fun ba=>exists_congr fun v=>and_congr ?_ Iff.rfl
      have bH := oH.transitive a aH b ba
      exact agree b v bH ((edge b a).mpr ⟨bH,aH,ba⟩)
    apply Z.1.eq_of_same_members
    intro x
    rw [(sat G a C).mp hc x,(sat D a C').mp hd x]
    apply and_congr Iff.rfl
    apply or_congr Iff.rfl
    apply or_congr (old x)
    exact or_congr (and_congr Iff.rfl (exists_congr fun y=>and_congr Iff.rfl (and_congr Iff.rfl (old y))))
      (and_congr Iff.rfl (forall_congr' fun y=>imp_congr_right fun _=>imp_congr_right fun _=>old y))
  obtain ⟨G,fn,law⟩ := wf_bounded_recursion_l I ht hu Z wf
  exact ⟨P,G,pow,fn,fun a C ac=>(sat G a C).mp (law a C ac)⟩

#print axioms attractor_stages
end UltimateL.HODSeat.UBScaleSource
