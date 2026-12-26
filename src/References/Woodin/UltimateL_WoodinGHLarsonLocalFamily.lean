import UltimateL_WoodinGHLarsonPartitionForcing

/-! Collect exactly the partitions used by one local Boolean code,
including every digit partition. The families and their unnumbered
poset and rows are actual sets of the model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonTruthPartition / ghLarsonTruthPartition_m (X T H L F a Parts) in M using Z :=
  ⟪∀ c, c ∈ Parts ↔ (∃ x, x ∈ c) ∧ GhLarsonTruthCell(X,T,H,L,F,a,c)⟫

set_predicate GhLarsonUnionPartition / ghLarsonUnionPartition_m (X T H L F a Parts) in M using Z :=
  ⟪∀ c, c ∈ Parts ↔ (∃ x, x ∈ c) ∧ GhLarsonUnionCell(X,T,H,L,F,a,c)⟫

set_predicate GhLarsonDigitCell / ghLarsonDigitCell_m (w X i c) in M :=
  ⟪∃ a ∈ w, ∀ x, x ∈ c ↔ x ∈ X ∧ rd_entry0_sat_l(i,a,x)⟫

set_predicate GhLarsonDigitPartition / ghLarsonDigitPartition_m (w X i Parts) in M :=
  ⟪∀ c, c ∈ Parts ↔ (∃ x, x ∈ c) ∧ GhLarsonDigitCell(w,X,i,c)⟫

include Z in
theorem gh_larson_digit_partition {w X i : M.Domain}
    (realX : ∀ x, M.mem x X → Fn0_d w w x) (iw : M.mem i w) :
    ∃ Parts, GhLarsonPartition X Parts ∧ GhLarsonDigitPartition w X i Parts := by
  obtainₛ W,pow := ⟪𝒫(X)⟫
  obtainₛ Parts,get := ⟪c ∈ W | (∃ x, x ∈ c) ∧ GhLarsonDigitCell(w,X,i,c)⟫
  have bound {c} (h : GhLarsonDigitCell w X i c) : M.MemberSubset c X := by
    obtain ⟨_,_,h⟩ := h
    exact fun x xc => ((h x).mp xc).1
  have read : GhLarsonDigitPartition w X i Parts :=
    fun c => (get c).trans ⟨And.right,fun h => ⟨(pow c).mpr (bound h.2),h⟩⟩
  refine ⟨Parts,⟨fun c cp => ⟨bound ((read c).mp cp).2,((read c).mp cp).1⟩,?_,?_⟩,read⟩
  · intro x xx
    obtain ⟨a,aw,xa⟩ := (fn0_function_l K (realX x xx)).2.2 i iw
    obtainₛ C,cC := ⟪u ∈ X | rd_entry0_sat_l(i,a,u)⟫
    have xc := (cC x).mpr ⟨xx,xa⟩
    exact ⟨C,(read C).mpr ⟨⟨x,xc⟩,a,aw,cC⟩,xc⟩
  · intro c d x cp dp xc xd
    obtain ⟨_,a,_,cc⟩ := (read c).mp cp
    obtain ⟨_,b,_,dd⟩ := (read d).mp dp
    obtain ⟨xx,xa⟩ := (cc x).mp xc
    have ab := (fn0_function_l K (realX x xx)).1.2 i a b xa ((dd x).mp xd).2
    subst b
    exact Z.1.eq_of_same_members c d fun u => (cc u).trans (dd u).symm

set_predicate GhLarsonFamilyPart / ghLarsonFamilyPart_m (w X T H L F Parts) in M using Z :=
  ⟪(∃ a ∈ T, GhLarsonTruthPartition(X,T,H,L,F,a,Parts)) ∨
    (∃ a ∈ T, a ∉ L ∧ (¬ ∃ s, rd_entry0_sat_l(a,s,F)) ∧ GhLarsonUnionPartition(X,T,H,L,F,a,Parts)) ∨
    (∃ i ∈ w, GhLarsonDigitPartition(w,X,i,Parts))⟫

structure GhLarsonLocalFamily (w X T H L F S : M.Domain) : Prop where
  family : ∀ Parts, M.mem Parts S ↔ GhLarsonFamilyPart Z w X T H L F Parts
  parts : ∀ Parts, M.mem Parts S → GhLarsonPartition X Parts
  truth : ∀ a, M.mem a T → ∃ Parts, M.mem Parts S ∧ GhLarsonTruthPartition Z X T H L F a Parts
  union : ∀ a, M.mem a T → ¬M.mem a L → (¬∃ s, Rd_entry_d a s F) →
    ∃ Parts, M.mem Parts S ∧ GhLarsonUnionPartition Z X T H L F a Parts
  digit : ∀ i, M.mem i w → ∃ Parts, M.mem Parts S ∧ GhLarsonDigitPartition w X i Parts

theorem gh_larson_partition_family_exists {w X δ T H L F : M.Domain}
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ) (realX : ∀ x, M.mem x X → Fn0_d w w x) :
    ∃ S, GhLarsonLocalFamily Z w X T H L F S := by
  have part {Parts} (h : GhLarsonFamilyPart Z w X T H L F Parts) : GhLarsonPartition X Parts := by
    rcases h with ⟨a,_,ar⟩|⟨a,_,_,_,ar⟩|⟨i,iw,ar⟩
    · obtain ⟨C,Cp,cr⟩ := gh_larson_truth_partition Z X T H L F a
      have eq := Z.1.eq_of_same_members Parts C fun c => (ar c).trans (cr c).symm
      exact eq.symm ▸ Cp
    · obtain ⟨C,Cp,cr⟩ := gh_larson_first_true_partition Z (X:=X) (H:=H) (L:=L) (F:=F) (a:=a) ord sub
      have eq := Z.1.eq_of_same_members Parts C fun c => (ar c).trans (cr c).symm
      exact eq.symm ▸ Cp
    · obtain ⟨C,Cp,cr⟩ := gh_larson_digit_partition Z realX iw
      have eq := Z.1.eq_of_same_members Parts C fun c => (ar c).trans (cr c).symm
      exact eq.symm ▸ Cp
  obtainₛ P,pP := ⟪𝒫(X)⟫
  obtainₛ PP,ppP := ⟪𝒫(P)⟫
  obtainₛ S,sS := ⟪Parts ∈ PP | GhLarsonFamilyPart(w,X,T,H,L,F,Parts)⟫
  have memS Parts : M.mem Parts S ↔ GhLarsonFamilyPart Z w X T H L F Parts :=
    (sS Parts).trans ⟨And.right,fun h =>
      ⟨(ppP Parts).mpr (fun c cp => (pP c).mpr ((part h).block c cp).1),h⟩⟩
  refine ⟨S,memS,fun A aA => part ((memS A).mp aA),?_,?_,?_⟩
  · intro a at'
    obtain ⟨C,_,cC⟩ := gh_larson_truth_partition Z X T H L F a
    exact ⟨C,(memS C).mpr (.inl ⟨a,at',cC⟩),cC⟩
  · intro a at' noNeg noLeaf
    obtain ⟨C,_,cC⟩ := gh_larson_first_true_partition Z (X:=X) (H:=H) (L:=L) (F:=F) (a:=a) ord sub
    exact ⟨C,(memS C).mpr (.inr (.inl ⟨a,at',noNeg,noLeaf,cC⟩)),cC⟩
  · intro i iw
    obtain ⟨C,_,cC⟩ := gh_larson_digit_partition Z realX iw
    exact ⟨C,(memS C).mpr (.inr (.inr ⟨i,iw,cC⟩)),cC⟩

theorem gh_larson_local_partition_code {w X δ T H L F : M.Domain}
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ) (realX : ∀ x, M.mem x X → Fn0_d w w x) :
    ∃ S U P Q B, GhLarsonLocalFamily Z w X T H L F S ∧
      GhLarsonPartitionForcing Z w X S U P Q B := by
  obtain ⟨S,family⟩ := gh_larson_partition_family_exists Z (H:=H) (L:=L) (F:=F) ord sub realX
  obtain ⟨U,P,Q,B,code⟩ := gh_larson_partition_forcing_exists Z w X S
  exact ⟨S,U,P,Q,B,family,code⟩

/-- Every selected generic through the generated rows reads the same
Boolean truth at the actual input y. The graph is not replaced. -/
theorem gh_larson_local_partition_value {w Wds X T H L F S U P Q B Y G τ y r : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w w Wds) (graph : GhLarsonCylinderDiagram Z Wds T H L F)
    (family : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B) (g : GhLarsonSetFilter X P Q B Y G)
    (sy : M.MemberSubset S Y) (realX : ∀ x, M.mem x X → Fn0_d w w x)
    (yf : Fn0_d w w y) (value : GhLarsonValueOn w τ G y)
    (digits : ∀ p i a, M.mem p P → GhLarsonNamePair τ p i a → ∀ x, M.mem x p → Rd_entry_d i a x)
    (rt : M.mem r T) (allX : ∀ x, M.mem x X → GhLarsonNodeSat Z T H L F r x) :
    GhLarsonNodeSat Z T H L F r y := by
  have decide a (at' : M.mem a T) : GhLarsonNodePositive Z T H L F G a ∨ GhLarsonNodeNegative Z T H L F G a := by
    obtain ⟨Parts,inS,cc⟩ := family.truth a at'
    obtain ⟨D,dd⟩ := (code.rowDomain Parts).mp inS
    exact gh_larson_truth_row_hit Z g ((code.row Parts D).mp dd).2 dd (sy Parts inS)
      (fun c cp => ((cc c).mp cp).2)
  have unions a (at' : M.mem a T) (noNeg : ¬M.mem a L) (noLeaf : ¬∃ s, Rd_entry_d a s F) :
      GhLarsonUnionHit Z T H L F G a := by
    obtain ⟨Parts,inS,cc⟩ := family.union a at' noNeg noLeaf
    obtain ⟨D,dd⟩ := (code.rowDomain Parts).mp inS
    exact gh_larson_union_row_hit Z g ((code.row Parts D).mp dd).2 dd (sy Parts inS)
      (fun c cp => ((cc c).mp cp).2)
  obtain ⟨V,ev,labels⟩ := gh_larson_boolean_truth_assignment Z hw fs graph g realX yf value digits decide unions
  obtain ⟨p,pg⟩ := g.isFilter.2.2.1
  have pX := (g.condition p (g.isFilter.1 p pg)).1
  exact ⟨V,ev,(labels r).mpr ⟨rt,p,pg,fun x xp => allX x (pX x xp)⟩⟩

#print axioms gh_larson_digit_partition
#print axioms gh_larson_partition_family_exists
#print axioms gh_larson_local_partition_code
#print axioms gh_larson_local_partition_value
end UltimateL.Intro.RankMarker
