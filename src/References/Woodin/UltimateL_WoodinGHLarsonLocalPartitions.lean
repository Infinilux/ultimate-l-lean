import UltimateL_WoodinGHLarsonLocalBoolean

/-! Build the actual truth and first-true-child partitions in the
model. Finite-intersection closure of the condition set makes each
associated row dense and open. No ordinal enumeration of rows is
assumed to be available from this file. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhLarsonPartition (X Parts : M.Domain) : Prop where
  block : ∀ c, M.mem c Parts → M.MemberSubset c X ∧ ∃ x, M.mem x c
  cover : ∀ x, M.mem x X → ∃ c, M.mem c Parts ∧ M.mem x c
  unique : ∀ c d x, M.mem c Parts → M.mem d Parts → M.mem x c → M.mem x d → c=d

set_predicate GhLarsonTruthCell / ghLarsonTruthCell_m (X T H L F a c) in M using Z :=
  ⟪(∀ x, x ∈ c ↔ x ∈ X ∧ GhLarsonNodeSat(T,H,L,F,a,x)) ∨
    (∀ x, x ∈ c ↔ x ∈ X ∧ ¬ GhLarsonNodeSat(T,H,L,F,a,x))⟫

theorem gh_larson_truth_partition (X T H L F a : M.Domain) :
    ∃ Parts, GhLarsonPartition X Parts ∧
      ∀ c, M.mem c Parts ↔ (∃ x, M.mem x c) ∧ GhLarsonTruthCell Z X T H L F a c := by
  classical
  obtainₛ W,pow := ⟪𝒫(X)⟫
  obtainₛ Parts,get := ⟪c ∈ W | (∃ x, x ∈ c) ∧ GhLarsonTruthCell(X,T,H,L,F,a,c)⟫
  have bound {c} (h : GhLarsonTruthCell Z X T H L F a c) : M.MemberSubset c X := by
    rcases h with h|h <;> exact fun x xc => ((h x).mp xc).1
  have read c : M.mem c Parts ↔ (∃ x, M.mem x c) ∧ GhLarsonTruthCell Z X T H L F a c :=
    (get c).trans ⟨And.right,fun h => ⟨(pow c).mpr (bound h.2),h⟩⟩
  refine ⟨Parts,⟨fun c cp => ⟨bound ((read c).mp cp).2,((read c).mp cp).1⟩,?_,?_⟩,read⟩
  · intro x xX
    by_cases hit : GhLarsonNodeSat Z T H L F a x
    · obtainₛ A,ha := ⟪u ∈ X | GhLarsonNodeSat(T,H,L,F,a,u)⟫
      have xa := (ha x).mpr ⟨xX,hit⟩
      exact ⟨A,(read A).mpr ⟨⟨x,xa⟩,.inl ha⟩,xa⟩
    · obtainₛ A,ha := ⟪u ∈ X | ¬ GhLarsonNodeSat(T,H,L,F,a,u)⟫
      have xa := (ha x).mpr ⟨xX,hit⟩
      exact ⟨A,(read A).mpr ⟨⟨x,xa⟩,.inr ha⟩,xa⟩
  · intro c d x cp dp xc xd
    rcases ((read c).mp cp).2 with cpos|cneg <;> rcases ((read d).mp dp).2 with dpos|dneg
    · exact Z.1.eq_of_same_members c d fun u => (cpos u).trans (dpos u).symm
    · exact (((dneg x).mp xd).2 ((cpos x).mp xc).2).elim
    · exact (((cneg x).mp xc).2 ((dpos x).mp xd).2).elim
    · exact Z.1.eq_of_same_members c d fun u => (cneg u).trans (dneg u).symm

set_predicate GhLarsonFirstTrueChild / ghLarsonFirstTrueChild_m (T H L F a b x) in M using Z :=
  ⟪b ∈ T ∧ rd_entry0_sat_l(b,a,H) ∧ GhLarsonNodeSat(T,H,L,F,b,x) ∧
    ∀ c ∈ b, c ∈ T → rd_entry0_sat_l(c,a,H) → ¬ GhLarsonNodeSat(T,H,L,F,c,x)⟫

set_predicate GhLarsonAllChildrenFalse / ghLarsonAllChildrenFalse_m (T H L F a x) in M using Z :=
  ⟪∀ b ∈ T, rd_entry0_sat_l(b,a,H) → ¬ GhLarsonNodeSat(T,H,L,F,b,x)⟫

set_predicate GhLarsonUnionCell / ghLarsonUnionCell_m (X T H L F a c) in M using Z :=
  ⟪(∀ x, x ∈ c ↔ x ∈ X ∧ GhLarsonAllChildrenFalse(T,H,L,F,a,x)) ∨
    (∃ b ∈ T, rd_entry0_sat_l(b,a,H) ∧
      ∀ x, x ∈ c ↔ x ∈ X ∧ GhLarsonFirstTrueChild(T,H,L,F,a,b,x))⟫

set_option maxHeartbeats 1300000 in
theorem gh_larson_first_true_partition {δ X T H L F a : M.Domain}
    (ord : M.IsOrdinal δ) (sub : M.MemberSubset T δ) :
    ∃ Parts, GhLarsonPartition X Parts ∧
      ∀ c, M.mem c Parts ↔ (∃ x, M.mem x c) ∧ GhLarsonUnionCell Z X T H L F a c := by
  classical
  obtainₛ W,pow := ⟪𝒫(X)⟫
  obtainₛ Parts,get := ⟪c ∈ W | (∃ x, x ∈ c) ∧ GhLarsonUnionCell(X,T,H,L,F,a,c)⟫
  have bound {c} (h : GhLarsonUnionCell Z X T H L F a c) : M.MemberSubset c X := by
    rcases h with h|⟨_,_,_,h⟩ <;> exact fun x xc => ((h x).mp xc).1
  have read c : M.mem c Parts ↔ (∃ x, M.mem x c) ∧ GhLarsonUnionCell Z X T H L F a c :=
    (get c).trans ⟨And.right,fun h => ⟨(pow c).mpr (bound h.2),h⟩⟩
  refine ⟨Parts,⟨fun c cp => ⟨bound ((read c).mp cp).2,((read c).mp cp).1⟩,?_,?_⟩,read⟩
  · intro x xX
    obtainₛ D,sel := ⟪b ∈ T | rd_entry0_sat_l(b,a,H) ∧ GhLarsonNodeSat(T,H,L,F,b,x)⟫
    by_cases yes : ∃ b, M.mem b D
    · obtain ⟨b,bD,min⟩ := KP.mem_minimal_exists_d K yes
      obtain ⟨bt,ba,bx⟩ := (sel b).mp bD
      have first : GhLarsonFirstTrueChild Z T H L F a b x :=
        ⟨bt,ba,bx,fun c cb ct ca cx => min c ((sel c).mpr ⟨ct,ca,cx⟩) cb⟩
      obtainₛ A,ha := ⟪u ∈ X | GhLarsonFirstTrueChild(T,H,L,F,a,b,u)⟫
      have xa := (ha x).mpr ⟨xX,first⟩
      exact ⟨A,(read A).mpr ⟨⟨x,xa⟩,.inr ⟨b,bt,ba,ha⟩⟩,xa⟩
    · have none : GhLarsonAllChildrenFalse Z T H L F a x :=
        fun b bt ba bx => yes ⟨b,(sel b).mpr ⟨bt,ba,bx⟩⟩
      obtainₛ A,ha := ⟪u ∈ X | GhLarsonAllChildrenFalse(T,H,L,F,a,u)⟫
      have xa := (ha x).mpr ⟨xX,none⟩
      exact ⟨A,(read A).mpr ⟨⟨x,xa⟩,.inl ha⟩,xa⟩
  · intro c d x cp dp xc xd
    rcases ((read c).mp cp).2 with noneC|⟨b,bt,ba,firstC⟩ <;>
      rcases ((read d).mp dp).2 with noneD|⟨e,et,ea,firstD⟩
    · exact Z.1.eq_of_same_members c d fun u => (noneC u).trans (noneD u).symm
    · have hx := ((firstD x).mp xd).2
      exact (((noneC x).mp xc).2 e et ea hx.2.2.1).elim
    · have hx := ((firstC x).mp xc).2
      exact (((noneD x).mp xd).2 b bt ba hx.2.2.1).elim
    · have hb := ((firstC x).mp xc).2
      have he := ((firstD x).mp xd).2
      have same : b=e := by
        rcases ord.compare_eq_l Z.1 (sub b bt) (sub e et) with eqq|be|eb
        · exact eqq
        · exact (he.2.2.2 b be bt ba hb.2.2.1).elim
        · exact (hb.2.2.2 e eb et ea he.2.2.1).elim
      subst e
      exact Z.1.eq_of_same_members c d fun u => (firstC u).trans (firstD u).symm

set_predicate GhLarsonPartitionRow / ghLarsonPartitionRow_m (P Parts D) in M :=
  ⟪∀ p, p ∈ D ↔ p ∈ P ∧ ∃ c ∈ Parts, p ⊆ c⟫

include Z in
theorem gh_larson_partition_row (P Parts : M.Domain) :
    ∃ D, GhLarsonPartitionRow (M:=M) P Parts D := by
  obtainₛ D,row := ⟪p ∈ P | ∃ c ∈ Parts, p ⊆ c⟫
  exact ⟨D,row⟩

/-- Dense, open in the original strong-to-weak order, provided P is
closed under taking nonempty intersections with a partition cell. -/
theorem gh_larson_partition_row_dense_open {X P Q Parts D : M.Domain}
    (part : GhLarsonPartition X Parts) (row : GhLarsonPartitionRow P Parts D)
    (conditions : ∀ p, M.mem p P → M.MemberSubset p X ∧ ∃ x, M.mem x p)
    (meet : ∀ p c, M.mem p P → M.mem c Parts → (∃ x, M.mem x p ∧ M.mem x c) →
      ∃ q, M.mem q P ∧ ∀ x, M.mem x q ↔ M.mem x p ∧ M.mem x c)
    (order : ∀ p q, M.mem p P → M.mem q P → (Rd_entry_d p q Q ↔ M.MemberSubset p q)) :
    (∀ p, M.mem p P → ∃ q, M.mem q D ∧ Rd_entry_d q p Q) ∧
    (∀ p, M.mem p D → ∀ q, M.mem q P → Rd_entry_d q p Q → M.mem q D) := by
  constructor
  · intro p pp
    obtain ⟨pX,x,xp⟩ := conditions p pp
    obtain ⟨c,cp,xc⟩ := part.cover x (pX x xp)
    obtain ⟨q,qp,qr⟩ := meet p c pp cp ⟨x,xp,xc⟩
    exact ⟨q,(row q).mpr ⟨qp,c,cp,fun u uq => ((qr u).mp uq).2⟩,
      (order q p qp pp).mpr fun u uq => ((qr u).mp uq).1⟩
  · intro p pd q qp oq
    obtain ⟨pp,c,cp,pc⟩ := (row p).mp pd
    exact (row q).mpr ⟨qp,c,cp,fun x xq => pc x ((order q p qp pp).mp oq x xq)⟩

variable {X P Q B Y G Parts D j T H L F a : M.Domain}

theorem gh_larson_truth_row_hit (g : GhLarsonSetFilter X P Q B Y G)
    (row : GhLarsonPartitionRow P Parts D) (listed : Rd_entry_d j D B) (jy : M.mem j Y)
    (cells : ∀ c, M.mem c Parts → GhLarsonTruthCell Z X T H L F a c) :
    GhLarsonNodePositive Z T H L F G a ∨ GhLarsonNodeNegative Z T H L F G a := by
  obtain ⟨_,_,_,_,_,meet⟩ := g.isFilter
  obtain ⟨p,pg,pd⟩ := meet j jy D listed
  obtain ⟨_,c,cp,pc⟩ := (row p).mp pd
  rcases cells c cp with pos|neg
  · exact .inl ⟨p,pg,fun x xp => ((pos x).mp (pc x xp)).2⟩
  · exact .inr ⟨p,pg,fun x xp => ((neg x).mp (pc x xp)).2⟩

theorem gh_larson_union_row_hit (g : GhLarsonSetFilter X P Q B Y G)
    (row : GhLarsonPartitionRow P Parts D) (listed : Rd_entry_d j D B) (jy : M.mem j Y)
    (cells : ∀ c, M.mem c Parts → GhLarsonUnionCell Z X T H L F a c) :
    GhLarsonUnionHit Z T H L F G a := by
  obtain ⟨_,_,_,_,_,meet⟩ := g.isFilter
  obtain ⟨p,pg,pd⟩ := meet j jy D listed
  obtain ⟨_,c,cp,pc⟩ := (row p).mp pd
  refine ⟨p,pg,?_⟩
  rcases cells c cp with none|⟨b,bt,ba,first⟩
  · refine .inl ?_
    rintro x xp ⟨b,bt,ba,bx⟩
    exact ((none x).mp (pc x xp)).2 b bt ba bx
  · exact .inr ⟨b,bt,ba,fun x xp => ((first x).mp (pc x xp)).2.2.2.1⟩

#print axioms gh_larson_truth_partition
#print axioms gh_larson_first_true_partition
#print axioms gh_larson_partition_row
#print axioms gh_larson_partition_row_dense_open
#print axioms gh_larson_truth_row_hit
#print axioms gh_larson_union_row_hit
end UltimateL.Intro.RankMarker
