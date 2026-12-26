import UltimateL_WoodinGHTemplateDerivation

/-! Compare a candidate presentation and its rank witness by
the number of the next measure, then by the next ordinal. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhSlotScan (w I N : M.Domain) : Prop :=
  (∀ i, M.mem i w → ∃ s, M.mem s I ∧ Rd_entry_d i s N) ∧
    ∀ i s t, Rd_entry_d i s N → Rd_entry_d i t N → s = t

theorem gh_lookup {w I N : M.Domain} (idx : Fseq_space_d J w w I)
    (enum : GhEnumeration (M := M) w N) : GhSlotScan (M := M) w I N := by
  refine ⟨?_,enum.2.1⟩
  intro i iw
  obtain ⟨s,is'⟩ := enum.1 i iw
  obtain ⟨k,kw,_,sf⟩ := enum.2.2.1 i s is'
  exact ⟨s,(idx s).mpr ⟨k,kw,fn0_function_l K sf⟩,is'⟩

variable {w N H D β I p W F G t u i j : M.Domain}
    (hw : M.IsOmega w) (scan : GhSlotScan (M := M) w I N)
    (ob : M.IsOrdinal β) (op : M.IsOrdinal p)
    (bij : M.IsSetInjectionFromTo J H D β)
    (ok : ∀ F t, Rd_entry_d F t W → Fn0_d I D F ∧ Fn0_d w p t)

set_predicate GhLetter / ghLetter_m (N H F t i b a) in M :=
  ⟪∃ s U, rd_entry0_sat_l(i,s,N) ∧ rd_entry0_sat_l(s,U,F) ∧ rd_entry0_sat_l(U,b,H) ∧
    rd_entry0_sat_l(i,a,t)⟫

set_predicate GhSame / ghSame_m (N H F t G u i) in M :=
  ⟪∀ b a, GhLetter(N,H,F,t,i,b,a) ↔ GhLetter(N,H,G,u,i,b,a)⟫

set_predicate GhPast / ghPast_m (N H F t G u i) in M :=
  ⟪∀ j ∈ i, GhSame(N,H,F,t,G,u,j)⟫

set_predicate GhOptimal / ghOptimal_m (W N H i F t) in M :=
  ⟪rd_entry0_sat_l(F,t,W) ∧ ∀ j ∈ i, ∀ G u, rd_entry0_sat_l(G,u,W) →
    GhPast(N,H,F,t,G,u,j) → ∀ b a d c, GhLetter(N,H,F,t,j,b,a) → GhLetter(N,H,G,u,j,d,c) →
      b ⊆ d ∧ (GhEqual(b,d) → a ⊆ c)⟫

include scan bij ok in
theorem gh_letter (ft : Rd_entry_d F t W) (iw : M.mem i w) :
    ∃ b a, M.mem b β ∧ M.mem a p ∧ GhLetter (M := M) N H F t i b a := by
  obtain ⟨s,si,is'⟩ := scan.1 i iw
  obtain ⟨U,ud,su⟩ := (ok F t ft).1.2.1 s (si)
  obtain ⟨b,bb,ub⟩ := bij.1.2.2 U ud
  obtain ⟨a,ap,ia⟩ := (ok F t ft).2.2.1 i iw
  exact ⟨b,a,bb,ap,s,U,is',su,ub,ia⟩

include scan bij ok in
theorem gh_letter_unique {b a d c : M.Domain} (ft : Rd_entry_d F t W)
    (h : GhLetter (M := M) N H F t i b a) (k : GhLetter (M := M) N H F t i d c) :
    b = d ∧ a = c := by
  obtain ⟨s,U,is',su,ub,ia⟩ := h
  obtain ⟨r,V,ir,rv,vd,ic⟩ := k
  obtain rfl := scan.2 _ _ _ is' ir
  obtain rfl := (fn0_function_l K (ok F t ft).1).1.2 _ _ _ su rv
  exact ⟨bij.1.1.2 _ _ _ ub vd,(fn0_function_l K (ok F t ft).2).1.2 _ _ _ ia ic⟩

theorem gh_optimal_move (oi : M.IsOrdinal i) (best : GhOptimal (M := M) W N H i F t)
    (gu : Rd_entry_d G u W) (eq : GhPast (M := M) N H F t G u i) :
    GhOptimal (M := M) W N H i G u := by
  refine ⟨gu,?_⟩
  intro j ji A v av past b a d c left right
  exact best.2 j ji A v av (fun k kj r l =>
    (eq k (oi.transitive j ji k kj) r l).trans (past k kj r l))
    b a d c ((eq j ji b a).mpr left) right

theorem gh_optimal_down (ij : M.MemberSubset i j) (best : GhOptimal (M := M) W N H j F t) :
    GhOptimal (M := M) W N H i F t :=
  ⟨best.1,fun k ki => best.2 k (ij k ki)⟩

#print axioms gh_letter
#print axioms gh_letter_unique
#print axioms gh_optimal_move
#print axioms gh_optimal_down
#print axioms gh_lookup
end UltimateL.Intro.RankMarker
