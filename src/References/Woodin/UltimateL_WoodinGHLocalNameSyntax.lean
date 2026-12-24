import UltimateL_WoodinGHLocalNameStorage
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax
import YesMetaZFC.SetTheory.FinitaryProof

/-! Literal bounded syntax for finite local Jensen names. The ordinal
tape has one entry per row. The real input consists of a natural-digit
matrix and a payload matrix. A row of the former names its instruction,
its internal rank, and (for one of the thirteen rudimentary operations)
three dependencies of strictly smaller rank. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLNCell / ghLNCell_m (w f g q i j a) in M :=
  ⟪∃ h ∈ w, rd_entry0_sat_l(h,i,f) ∧ rd_entry0_sat_l(h,j,g) ∧ rd_entry0_sat_l(h,a,q)⟫

theorem gh_ln_cell_delta {n} (w f g q i j a : Term n) :
    (ghLNCell_m w f g q i j a).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))

variable (k : Nat) in
set_predicate GhLNCol / ghLNCol_m (w f g q i a) in M :=
  ⟪∃ j ∈ w, num0_sat_l[k] (j) ∧ GhLNCell(w,f,g,q,i,j,a)⟫

theorem gh_ln_col_delta {n} (k : Nat) (w f g q i a : Term n) :
    (ghLNCol_m k w f g q i a).IsDelta0 :=
  .existsMem _ (.conj (num0_delta_l ..) (gh_ln_cell_delta ..))

variable (k : Nat) in
set_predicate GhLNTag / ghLNTag_m (w f g q i) in M :=
  ⟪∃ a ∈ w, num0_sat_l[k] (a) ∧ GhLNCol[0] (w,f,g,q,i,a)⟫

theorem gh_ln_tag_delta {n} (k : Nat) (w f g q i : Term n) :
    (ghLNTag_m k w f g q i).IsDelta0 :=
  .existsMem _ (.conj (num0_delta_l ..) (gh_ln_col_delta ..))

set_predicate GhLNLower / ghLNLower_m (w f g q j i) in M :=
  ⟪∃ l ∈ w, ∃ h ∈ w, GhLNCol[1] (w,f,g,q,j,l) ∧ GhLNCol[1] (w,f,g,q,i,h) ∧ l ∈ h⟫

theorem gh_ln_lower_delta {n} (w f g q j i : Term n) :
    (ghLNLower_m w f g q j i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (gh_ln_col_delta ..) (.conj (gh_ln_col_delta ..) (.mem _ _))))

set_predicate GhLNPayload / ghLNPayload_m (w f g s i b) in M :=
  ⟪∀ j ∈ w, ∀ a ∈ w, rd_entry0_sat_l(j,a,b) ↔ GhLNCell(w,f,g,s,i,j,a)⟫

theorem gh_ln_payload_delta {n} (w f g s i b : Term n) :
    (ghLNPayload_m w f g s i b).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (gh_ln_cell_delta ..)))

set_predicate GhLNRud / ghLNRud_m (w f g q i a b c z) in M using (ZF.modelsKP Z)
    satisfies gh_ln_rud_read_l :=
  ⟪⋁ˡ k ∈ rd_menu_l, GhLNTag[pc_tag_l k + 2] (w,f,g,q,i) ∧ rd_graph_sat_l[k] (a,b,c,z)⟫

theorem gh_ln_rud_delta {n} (w f g q i a b c z : Term n) :
    (ghLNRud_m w f g q i a b c z).IsDelta0 :=
  rd_any_delta_l _ _ (fun _ => .conj (gh_ln_tag_delta ..) (rd_graph_delta_l ..))

theorem gh_ln_rud_iff {w f g q i a b c z : M.Domain} :
    GhLNRud w f g q i a b c z ↔
      ∃ k, GhLNTag (pc_tag_l k + 2) w f g q i ∧ Rd_fun_d k a b c z :=
  ⟨fun ⟨k,_,h⟩ => ⟨k,h⟩, fun ⟨k,h⟩ => ⟨k,rd_menu_mem_l k,h⟩⟩

set_predicate GhLNLine / ghLNLine_m (w f g R C γ FS G p q s V n i z) in M using Z,(ZF.modelsKP Z) :=
  ⟪(GhLNTag[0] (w,f,g,q,i) ∧ ∃ b ∈ R, GhLNPayload(w,f,g,s,i,b) ∧ rd_entry0_sat_l(b,z,FS)) ∨
    ((GhLNTag[1] (w,f,g,q,i) ∧ ∃ h ∈ γ, rd_entry0_sat_l(i,h,p) ∧ rd_entry0_sat_l(h,z,G)) ∨
      (∃ j₁ ∈ n, ∃ j₂ ∈ n, ∃ j₃ ∈ n,
        GhLNCol[2] (w,f,g,q,i,j₁) ∧ GhLNCol[3] (w,f,g,q,i,j₂) ∧ GhLNCol[4] (w,f,g,q,i,j₃) ∧
        GhLNLower(w,f,g,q,j₁,i) ∧ GhLNLower(w,f,g,q,j₂,i) ∧ GhLNLower(w,f,g,q,j₃,i) ∧
        ∃ a ∈ C, ∃ b ∈ C, ∃ c ∈ C,
          rd_entry0_sat_l(j₁,a,V) ∧ rd_entry0_sat_l(j₂,b,V) ∧ rd_entry0_sat_l(j₃,c,V) ∧
          GhLNRud(w,f,g,q,i,a,b,c,z)))⟫

theorem gh_ln_line_delta {d} (w f g R C γ FS G p q s V n i z : Term d) :
    (ghLNLine_m w f g R C γ FS G p q s V n i z).IsDelta0 :=
  .disj (.conj (gh_ln_tag_delta ..) (.existsMem _ (.conj (gh_ln_payload_delta ..) (rd_entry0_delta_l ..))))
    (.disj (.conj (gh_ln_tag_delta ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
      (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (gh_ln_col_delta ..) (.conj (gh_ln_col_delta ..) (.conj (gh_ln_col_delta ..)
          (.conj (gh_ln_lower_delta ..) (.conj (gh_ln_lower_delta ..) (.conj (gh_ln_lower_delta ..)
            (.existsMem _ (.existsMem _ (.existsMem _
              (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
                (gh_ln_rud_delta ..)))))))))))))))))

variable {w f g R C γ FS G p q s V n i z : M.Domain}

include Z in
theorem gh_ln_cell_unique (idx : Kc_index_d J w f g) (qf : Fn0_d w w q) {j a b : M.Domain}
    (ha : GhLNCell w f g q i j a) (hb : GhLNCell w f g q i j b) : a = b := by
  obtain ⟨l,_,li,lj,la⟩ := ha
  obtain ⟨h,_,hi,hj,hb⟩ := hb
  have e := oc_pair_unique_l J Z ((idx.read l i j).mp ⟨li,lj⟩).2.2 ((idx.read h i j).mp ⟨hi,hj⟩).2.2
  exact (fn0_function_l K qf).1.2 _ _ _ la (e.symm ▸ hb)

include Z in
theorem gh_ln_col_unique (idx : Kc_index_d J w f g) (qf : Fn0_d w w q) {k : Nat} {a b : M.Domain}
    (ha : GhLNCol k w f g q i a) (hb : GhLNCol k w f g q i b) : a = b := by
  obtain ⟨j,_,jn,ja⟩ := ha
  obtain ⟨l,_,ln,lb⟩ := hb
  obtain rfl := num_unique_l Z.1 jn ln
  exact gh_ln_cell_unique Z idx qf ja lb

include Z in
theorem gh_ln_tag_unique (idx : Kc_index_d J w f g) (qf : Fn0_d w w q) {k l : Nat}
    (ha : GhLNTag k w f g q i) (hb : GhLNTag l w f g q i) : k = l := by
  obtain ⟨a,_,an,aa⟩ := ha
  obtain ⟨b,_,bn,bb⟩ := hb
  obtain rfl := gh_ln_col_unique Z idx qf aa bb
  exact num_injective_l K an bn

include Z in
theorem gh_ln_payload_unique (real : Baire_d J w R) {a b : M.Domain}
    (ar : M.mem a R) (br : M.mem b R) (ha : GhLNPayload w f g s i a)
    (hb : GhLNPayload w f g s i b) : a = b := by
  let af := (real.2 a).mp ar
  let bf := (real.2 b).mp br
  apply af.1.1.eq_of_pairMember_iff Z.1 bf.1.1
  intro j d
  exact ⟨fun jd => (hb j (af.input_mem_of_pairMember jd) d (af.output_mem_of_pairMember jd)).mpr
    ((ha j (af.input_mem_of_pairMember jd) d (af.output_mem_of_pairMember jd)).mp jd),
    fun jd => (ha j (bf.input_mem_of_pairMember jd) d (bf.output_mem_of_pairMember jd)).mpr
      ((hb j (bf.input_mem_of_pairMember jd) d (bf.output_mem_of_pairMember jd)).mp jd)⟩

#print axioms gh_ln_tag_unique
#print axioms gh_ln_payload_unique
end UltimateL.Intro.RankMarker
