import UltimateL_WoodinGHCountableComponents

/-! Read the first digit to choose a component table. At the empty prefix every component has the same measure on the unique empty word. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (idx : Fseq_space_d J w w I) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (family : ∀ i, M.mem i w → ∀ E, GhIndexCell (M := M) R W i E → GhPresented Z w R θ E)

variable (hw : M.IsOmega w) (tab : Fn0_d w C F)
    (valid : ∀ i A, Rd_entry_d i A F → GhTailComponent (M := M) w I W P i A)

set_predicate GhTaggedRow / ghTaggedRow_m (z F s U) in M :=
  ⟪∃ i A, rd_entry0_sat_l(i,A,F) ∧ (∀ j, rd_entry0_sat_l(z,j,s) → GhEqual(i,j)) ∧
    rd_entry0_sat_l(s,U,A)⟫

set_predicate GhTaggedTable / ghTaggedTable_m (I z F G) in M :=
  ⟪(∃ B, Fn0_d(I,B,G)) ∧
    ∀ s U, rd_entry0_sat_l(s,U,G) ↔ s ∈ I ∧ GhTaggedRow(z,F,s,U)⟫

include Z zw idx tab valid in
theorem gh_tagged_total (si : M.mem s I) : ∃ U, GhTaggedRow (M := M) z F s U := by
  obtain ⟨n,_,sf⟩ := (idx s).mp si
  have choice : ∃ i, M.mem i w ∧ ∀ j, Rd_entry_d z j s → i = j := by
    by_cases h : M.mem z n
    · obtain ⟨i,iw,zi⟩ := sf.2.2 z h
      exact ⟨i,iw,fun j => sf.1.2 _ _ _ zi⟩
    exact ⟨z,zw,fun _ zj => (h (sf.input_mem_of_pairMember zj)).elim⟩
  obtain ⟨i,iw,sel⟩ := choice
  obtain ⟨A,_,ia⟩ := tab.2.1 i iw
  obtain ⟨_,af⟩ := (valid _ _ ia).1.1
  obtain ⟨U,_,su⟩ := af.2.1 s si
  exact ⟨U,i,A,ia,sel,su⟩

include Z hw zero zw idx tab valid in
theorem gh_tagged_unique (si : M.mem s I) (a : GhTaggedRow (M := M) z F s U)
    (b : GhTaggedRow (M := M) z F s V) : U = V := by
  obtain ⟨n,nw,sf⟩ := (idx s).mp si
  obtain ⟨i,A,ia,sel,su⟩ := a
  obtain ⟨j,B,jb,use,sv⟩ := b
  by_cases hit : M.mem z n
  · obtain ⟨l,_,zl⟩ := sf.2.2 z hit
    obtain rfl := (sel l zl).trans (use l zl).symm
    obtain rfl := (fn0_function_l K tab).1.2 _ _ _ ia jb
    obtain ⟨_,af⟩ := (valid _ _ ia).1.1
    exact (fn0_function_l K af).1.2 _ _ _ su sv
  have eq : n = z := by
    rcases (hw.isOrdinal K).compare_eq_l Z.1 nw zw with h|h|h
    · exact h
    · exact (zero _ h).elim
    exact (hit h).elim
  subst n
  obtain ⟨_,xs,u,_⟩ := (valid _ _ ia).1.2.1 s z U nw (fn0_of_function_l K sf) su
  obtain ⟨_,ys,v,_⟩ := (valid _ _ jb).1.2.1 s z V nw (fn0_of_function_l K sf) sv
  exact gh_root_filter Z zero xs u ys v

include Z hw zero zw idx tab valid in
theorem gh_tagged_table : ∃ G, GhTaggedTable (M := M) I z F G := by
  let φ : BinarySchema 2 := ⟨closedₛ ghTaggedRow_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [z,F].get i,fun _ => z⟩
  have sat s U : φ.denote ρ s U ↔ GhTaggedRow (M := M) z F s U := by
    simp only [φ,schema_read,ghTaggedRow_sat_l Z.1]
    rfl
  obtain ⟨B,G,fn,read⟩ := gh_plain_table Z φ ρ _ sat
    (fun s si => gh_tagged_total Z idx zw tab valid si)
    (fun s si _ _ => gh_tagged_unique Z idx zero zw hw tab valid si)
  exact ⟨G,⟨B,fn⟩,read⟩

#print axioms gh_tagged_total
#print axioms gh_tagged_unique
#print axioms gh_tagged_table
end UltimateL.Intro.RankMarker
