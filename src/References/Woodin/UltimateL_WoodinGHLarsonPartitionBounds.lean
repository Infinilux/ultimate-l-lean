import UltimateL_WoodinGHLarsonLocalFamily

/-! The underlying partition, not its syntax or a choice of enumerator,
injects into the powerset of X×X by its same-block relation. This is
the combinatorial bound used before the separate ordinal numbering. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonSameBlock / ghLarsonSameBlock_m (Parts x y) in M :=
  ⟪∃ c ∈ Parts, x ∈ c ∧ y ∈ c⟫

set_predicate GhLarsonPartitionRelation / ghLarsonPartitionRelation_m (X Parts E) in M :=
  ⟪∀ t, t ∈ E ↔ ∃ x ∈ X, ∃ y ∈ X, kpair0_sat_l(t,x,y) ∧ GhLarsonSameBlock(Parts,x,y)⟫

include Z in
theorem gh_larson_partition_same_block_ext {X A B : M.Domain}
    (a : GhLarsonPartition X A) (b : GhLarsonPartition X B)
    (same : ∀ x y, GhLarsonSameBlock A x y ↔ GhLarsonSameBlock B x y) : A=B := by
  have incl {C D} (c : GhLarsonPartition X C) (d : GhLarsonPartition X D)
      (equiv : ∀ x y, GhLarsonSameBlock C x y ↔ GhLarsonSameBlock D x y) :
      M.MemberSubset C D := by
    intro F fc
    obtain ⟨fx,x,xf⟩ := c.block F fc
    obtain ⟨H,hd,xh⟩ := d.cover x (fx x xf)
    have setEq : F=H := by
      apply Z.1.eq_of_same_members
      intro y
      constructor
      · intro yf
        obtain ⟨U,ud,xu,yu⟩ := (equiv x y).mp ⟨F,fc,xf,yf⟩
        exact (d.unique U H x ud hd xu xh) ▸ yu
      · intro yh
        obtain ⟨U,uc,xu,yu⟩ := (equiv x y).mpr ⟨H,hd,xh,yh⟩
        exact (c.unique U F x uc fc xu xf) ▸ yu
    exact setEq.symm ▸ hd
  exact Z.1.eq_of_same_members A B fun c => ⟨incl a b same c,incl b a (fun x y => (same x y).symm) c⟩

include Z in
private theorem larson_partition_relation_read {X Parts E : M.Domain}
    (part : GhLarsonPartition X Parts) (code : GhLarsonPartitionRelation X Parts E) (x y : M.Domain) :
    Rd_entry_d x y E ↔ GhLarsonSameBlock Parts x y := by
  constructor
  · rintro ⟨t,tp,te⟩
    obtain ⟨u,_,v,_,tu,uv⟩ := (code t).mp te
    obtain ⟨rfl,rfl⟩ := J.injective tp tu
    exact uv
  · rintro ⟨c,cp,xc,yc⟩
    obtain ⟨t,tp⟩ := J.total x y
    have cX := (part.block c cp).1
    exact ⟨t,tp,(code t).mpr ⟨x,cX x xc,y,cX y yc,tp,c,cp,xc,yc⟩⟩

/-- Actual injective set graph, with no bound or external enumeration
assumed for the family of partitions. -/
theorem gh_larson_partition_powerset_bound {X S XX PXX : M.Domain}
    (square : M.IsCartesianProduct J XX X X) (power : M.IsPowerSetOf PXX XX)
    (parts : ∀ Parts, M.mem Parts S → GhLarsonPartition X Parts) :
    M.CardinalLessOrEqual J S PXX := by
  obtainₛ (point) F,ff,read := ⟪Parts ∈ S ↦ E ∈ PXX | GhLarsonPartitionRelation(X,Parts,E)⟫ using J
  case value =>
    intro Parts _
    obtainₛ E,eE := ⟪t ∈ XX | ∃ x ∈ X, ∃ y ∈ X, kpair0_sat_l(t,x,y) ∧ GhLarsonSameBlock(Parts,x,y)⟫ using J
    have eqCode : GhLarsonPartitionRelation X Parts E :=
      fun t => (eE t).trans ⟨And.right,fun h => by
        obtain ⟨x,xx,y,yx,tp,xy⟩ := h
        exact ⟨(square t).mpr ⟨x,xx,y,yx,tp⟩,x,xx,y,yx,tp,xy⟩⟩
    refine ⟨E,(power E).mpr (fun t te => ((eE t).mp te).1),eqCode,?_⟩
    intro C cc
    exact Z.1.eq_of_same_members E C fun t => (eqCode t).trans (cc t).symm
  refine ⟨F,ff,?_⟩
  intro A B E aE bE
  obtain ⟨aS,aa⟩ := (read A E).mp aE
  obtain ⟨bS,bb⟩ := (read B E).mp bE
  exact gh_larson_partition_same_block_ext Z (parts A aS) (parts B bS) fun x y =>
    (larson_partition_relation_read Z (parts A aS) aa x y).symm.trans
      (larson_partition_relation_read Z (parts B bS) bb x y)

theorem gh_larson_condition_powerset_bound {w X S U P Q B PX : M.Domain}
    (code : GhLarsonPartitionForcing Z w X S U P Q B) (power : M.IsPowerSetOf PX X) :
    M.CardinalLessOrEqual J P PX :=
  ZF.exists_inclusionInjection Z J
    (fun p pp => (power p).mpr (gh_larson_partition_forcing_condition Z code pp).1)

#print axioms gh_larson_partition_same_block_ext
#print axioms gh_larson_partition_powerset_bound
#print axioms gh_larson_condition_powerset_bound
end UltimateL.Intro.RankMarker
