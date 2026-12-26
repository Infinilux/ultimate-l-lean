import UltimateL_WoodinGHLarsonODSyntaxOrder
import UltimateL_WoodinGHLarsonLocalFamily

/-! The actual partitions are ordinal-definable from the same finite
chart packet `(X,T,H,L,F)`, by their ordinal node or digit label. Use
the least native OD codes to give a single, parameter-only syntax
order. This avoids a choice of an enumeration or generator real. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonSyntaxParameter / ghLarsonSyntaxParameter_m (X T H L F b) in M :=
  ⟪∃ p q r, kpair0_sat_l(b,X,p) ∧ kpair0_sat_l(p,T,q) ∧
    kpair0_sat_l(q,H,r) ∧ kpair0_sat_l(r,L,F)⟫

include Z in
theorem gh_larson_syntax_parameter_exists_unique (X T H L F : M.Domain) :
    ∃ b, GhLarsonSyntaxParameter X T H L F b ∧
      ∀ b', GhLarsonSyntaxParameter X T H L F b' → b'=b := by
  obtain ⟨r,hr⟩ := J.total L F
  obtain ⟨q,hq⟩ := J.total H r
  obtain ⟨p,hp⟩ := J.total T q
  obtain ⟨b,hb⟩ := J.total X p
  refine ⟨b,⟨p,q,r,hb,hp,hq,hr⟩,?_⟩
  rintro b' ⟨p',q',r',hb',hp',hq',hr'⟩
  have er := J.unique hr' hr
  subst r'
  have eq := J.unique hq' hq
  subst q'
  have ep := J.unique hp' hp
  subst p'
  exact J.unique hb' hb

structure GhLarsonSyntaxODInputs (b X T H L F : M.Domain) : Prop where
  reals : Ob_d b X
  nodes : Ob_d b T
  edges : Ob_d b H
  complements : Ob_d b L
  leaves : Ob_d b F

include Z in
theorem gh_larson_syntax_parameter_reads {b X T H L F : M.Domain}
    (pair : GhLarsonSyntaxParameter X T H L F b) : GhLarsonSyntaxODInputs b X T H L F := by
  obtain ⟨p,q,r,hb,hp,hq,hr⟩ := pair
  obtain ⟨xb,pb⟩ := ob_pair_components_l Z b (ob_parameter_l Z b) hb
  obtain ⟨tb,qb⟩ := ob_pair_components_l Z b pb hp
  obtain ⟨hb,rb⟩ := ob_pair_components_l Z b qb hq
  obtain ⟨lb,fb⟩ := ob_pair_components_l Z b rb hr
  exact ⟨xb,tb,hb,lb,fb⟩

def ghLarsonSyntaxEnv (X T H L F a : M.Domain) : Env M 6 :=
  ⟨Fin.cases X (Fin.cases T (Fin.cases H (Fin.cases L (Fin.cases F (fun _ => a))))),fun _ => X⟩

theorem gh_larson_syntax_env_od {b X T H L F a : M.Domain}
    (od : GhLarsonSyntaxODInputs b X T H L F) (oa : Ob_d b a) :
    ∀ i, Ob_d b ((ghLarsonSyntaxEnv X T H L F a).bound i) :=
  Fin.cases od.reals (Fin.cases od.nodes (Fin.cases od.edges (Fin.cases od.complements
    (Fin.cases od.leaves (fun _ => oa)))))

include Z in
theorem gh_larson_ob_unique_from_predicate {n : Nat} {b x : M.Domain} (φ : UnarySchema n) (ρ : Env M n)
    (par : ∀ i, Ob_d b (ρ.bound i)) {P : M.Domain → Prop} (read : ∀ y, φ.denote ρ y ↔ P y)
    (good : P x) (one : ∀ y, P y → y=x) : Ob_d b x := by
  exact ob_closed_l Z b φ ρ par (fun y => (read y).trans ⟨one y,fun eq => eq.symm ▸ good⟩)

include Z in
theorem gh_larson_truth_partition_od {b X T H L F a Parts : M.Domain}
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (oa : M.IsOrdinal a)
    (part : GhLarsonTruthPartition Z X T H L F a Parts) : Ob_d b Parts := by
  let φ : UnarySchema 6 := ⟨closedₛ ghLarsonTruthPartition_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ := ghLarsonSyntaxEnv X T H L F a
  refine gh_larson_ob_unique_from_predicate Z φ ρ (gh_larson_syntax_env_od inputs (ob_ordinal_l Z b oa))
    (fun y => ?_) part (fun y same => Z.1.eq_of_same_members y Parts (fun c => (same c).trans (part c).symm))
  simp only [φ,schema_read]
  exact ghLarsonTruthPartition_sat_l Z Z.1 _ _ _ _ _ _ _ _

include Z in
theorem gh_larson_union_partition_od {b X T H L F a Parts : M.Domain}
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (oa : M.IsOrdinal a)
    (part : GhLarsonUnionPartition Z X T H L F a Parts) : Ob_d b Parts := by
  let φ : UnarySchema 6 := ⟨closedₛ ghLarsonUnionPartition_m (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) .newest⟩
  let ρ := ghLarsonSyntaxEnv X T H L F a
  refine gh_larson_ob_unique_from_predicate Z φ ρ (gh_larson_syntax_env_od inputs (ob_ordinal_l Z b oa))
    (fun y => ?_) part (fun y same => Z.1.eq_of_same_members y Parts (fun c => (same c).trans (part c).symm))
  simp only [φ,schema_read]
  exact ghLarsonUnionPartition_sat_l Z Z.1 _ _ _ _ _ _ _ _

include Z in
theorem gh_larson_digit_partition_od {b w X i Parts : M.Domain}
    (ow : M.IsOmega w) (odX : Ob_d b X) (iw : M.mem i w)
    (part : GhLarsonDigitPartition w X i Parts) : Ob_d b Parts := by
  let φ : UnarySchema 3 := ⟨closedₛ ghLarsonDigitPartition_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
  let ρ : Env M 3 := ⟨Fin.cases w (Fin.cases X (fun _ => i)),fun _ => X⟩
  refine gh_larson_ob_unique_from_predicate Z φ ρ
    (Fin.cases (ob_ordinal_l Z b (ow.isOrdinal K))
      (Fin.cases odX (fun _ => ob_ordinal_l Z b (ow.members_areOrdinals K i iw))))
    (fun y => ?_) part (fun y same => Z.1.eq_of_same_members y Parts (fun c => (same c).trans (part c).symm))
  simp only [φ,schema_read]
  exact ghLarsonDigitPartition_sat_l Z.1 _ _ _ _ _

include Z in
theorem gh_larson_local_partitions_od {b w κ X T H L F S : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (tκ : M.MemberSubset T κ)
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (family : GhLarsonLocalFamily Z w X T H L F S)
    {A : M.Domain} (aS : M.mem A S) : Ob_d b A := by
  rcases (family.family A).mp aS with ⟨a,aT,ar⟩|⟨a,aT,_,_,ar⟩|⟨i,iw,ar⟩
  · exact gh_larson_truth_partition_od Z inputs (oκ.mem (tκ a aT)) ar
  · exact gh_larson_union_partition_od Z inputs (oκ.mem (tκ a aT)) ar
  · exact gh_larson_digit_partition_od Z ow inputs.reals iw ar

set_predicate GhLarsonPartitionSyntax / ghLarsonPartitionSyntax_m (X T H L F S Q) in M using Z :=
  ⟪∃ b, GhLarsonSyntaxParameter(X,T,H,L,F,b) ∧ GhLarsonODSyntaxOrder(b,S,Q)⟫

theorem gh_larson_partition_syntax_exists_unique {w κ X T H L F S : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (tκ : M.MemberSubset T κ)
    (family : GhLarsonLocalFamily Z w X T H L F S) :
    ∃ Q, GhLarsonPartitionSyntax Z X T H L F S Q ∧ M.IsSetCodedWellOrder J Q S ∧
      ∀ Q', GhLarsonPartitionSyntax Z X T H L F S Q' → Q'=Q := by
  obtain ⟨b,pack,unique⟩ := gh_larson_syntax_parameter_exists_unique Z X T H L F
  obtain ⟨Q,order,well,one⟩ := gh_larson_od_syntax_order_exists_unique Z
    (fun _ ha => gh_larson_local_partitions_od Z ow oκ tκ (gh_larson_syntax_parameter_reads Z pack) family ha)
  refine ⟨Q,⟨b,pack,order⟩,well,?_⟩
  rintro Q' ⟨b',pack',order'⟩
  exact one Q' (unique b' pack' ▸ order')

#print axioms gh_larson_syntax_parameter_exists_unique
#print axioms gh_larson_local_partitions_od
#print axioms gh_larson_partition_syntax_exists_unique
end UltimateL.Intro.RankMarker
