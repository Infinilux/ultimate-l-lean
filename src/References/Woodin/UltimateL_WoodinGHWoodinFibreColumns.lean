import UltimateL_WoodinGHWoodinFibreChart

/-! ZF collection of each actual column of Woodin's local algebra family
over the whole index domain. No meta-level row choice is used to obtain
a representative of the all-functions product. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

def ghWidePick {α : Type} (k : Nat) (B O z L C : α) : α :=
  if k == 0 then B else if k == 1 then O else if k == 2 then z else if k == 3 then L else C

variable (k : Nat) in
set_predicate GhWidePickRel / ghWidePickRel_m (B O z L C q) in M using Z.1 :=
  ⟪if (k == 0) then Formula.satisfies_extensionalEq_iff_eq(q,B) else if (k == 1) then Formula.satisfies_extensionalEq_iff_eq(q,O) else if (k == 2) then Formula.satisfies_extensionalEq_iff_eq(q,z) else
    if (k == 3) then Formula.satisfies_extensionalEq_iff_eq(q,L) else Formula.satisfies_extensionalEq_iff_eq(q,C)⟫
variable (k : Nat) in
set_predicate GhWideColumn / ghWideColumn_m (w S F i q) in M using Z, K, Z.1, J :=
  ⟪∃ p B O z L C, rd_entry0_sat_l(i,p,F) ∧ GhWideFibre(w,S,p,i,B,O,z,L,C) ∧ GhWidePickRel[k] (B,O,z,L,C,q)⟫

private theorem pick_rel (k : Nat) (B O z L C q : M.Domain) :
    GhWidePickRel (M:=M) k B O z L C q ↔ q=ghWidePick k B O z L C := by
  unfold GhWidePickRel ghWidePick
  split <;> first | rfl | (split <;> first | rfl | (split <;> first | rfl | (split <;> rfl)))

private theorem pick_hod {p : M.Domain} (k : Nat) (B O z L C : (hb_model_l Z p).Domain) :
    Hb_d p (ghWidePick k B.val O.val z.val L.val C.val) := by
  unfold ghWidePick
  split
  · exact B.property
  split
  · exact O.property
  split
  · exact z.property
  split
  · exact L.property
  · exact C.property

theorem gh_wide_internal_column {w S D P F : M.Domain} (k : Nat)
    (hw : M.IsOmega w) (space : Fseq_space_d J w w S) (params : Fn0_d D P F)
    (grounds : ∀ i p, Rd_entry_d i p F → Hb_d p S ∧ Ob_d p i) :
    ∃ A G, Fn0_d D A G ∧
      (∀ i p q, Rd_entry_d i p F → Rd_entry_d i q G → Hb_d p q) ∧
      ∀ i p q, Rd_entry_d i p F → Rd_entry_d i q G →
      ∀ B O z L C, GhWideFibre Z w S p i B O z L C → q=ghWidePick k B O z L C := by
  have unique {i q p B O z L C} (ip : Rd_entry_d i p F) (row : GhWideFibre Z w S p i B O z L C)
      (h : GhWideColumn Z k w S F i q) : q = ghWidePick k B O z L C := by
    obtain ⟨p',b,o,t,l,c,ip',row',pick⟩ := h
    obtain rfl := (fn0_function_l K params).1.2 _ _ _ ip ip'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := gh_wide_fibre_unique Z row row'
    exact (pick_rel k _ _ _ _ _ _).mp pick
  have total i (hi : M.mem i D) : ∃ q, GhWideColumn Z k w S F i q := by
    obtain ⟨p,_,ip⟩ := params.2.1 i hi
    obtain ⟨b,o,t,l,c,row,_,_,_⟩ := gh_wide_fibre_exists Z hw space (grounds i p ip).1 (grounds i p ip).2
    exact ⟨_,p,_,_,_,_,_,ip,row,(pick_rel k _ _ _ _ _ _).mpr rfl⟩
  have single i (_ : M.mem i D) q r (a : GhWideColumn Z k w S F i q) (b : GhWideColumn Z k w S F i r) :
      q = r := by
    obtain ⟨p,B,O,z,L,C,ip,row,read⟩ := a
    exact ((pick_rel k _ _ _ _ _ _).mp read).trans (unique ip row b).symm
  obtainₛ (via [single]) A,ar := ⟪i ∈ D ↦ q | GhWideColumn[k] (w,S,F,i,q)⟫ using J
  obtainₛ (point) G,fn,rd := ⟪i ∈ D ↦ q ∈ A | GhWideColumn[k] (w,S,F,i,q)⟫ using J
  case bound => exact fun i q hi h => (ar q).mpr ⟨i,hi,h⟩
  refine ⟨A,G,fn0_of_function_l K fn,?_,fun _ _ _ ip iq _ _ _ _ _ row =>
    unique ip row ((rd _ _).mp iq).2⟩
  intro i p q ip iq
  obtain ⟨b,o,t,l,c,row,_,_,_⟩ := gh_wide_fibre_exists Z hw space (grounds i p ip).1 (grounds i p ip).2
  exact (unique ip row ((rd i q).mp iq).2).symm ▸ pick_hod Z k b o t l c

#print axioms gh_wide_internal_column
end UltimateL.Intro.RankMarker
