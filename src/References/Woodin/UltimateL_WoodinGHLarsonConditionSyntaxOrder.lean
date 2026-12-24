import UltimateL_WoodinGHLarsonLocalSyntaxOrder

/-! The actual conditions are finite intersections of genuine chart
cells. Each cell is OD from the same chart packet with ordinal
parameters; closure under internally finite subsets is proved in the
model's own finite-set induction, including nonstandard models. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem gh_larson_ob_set_from_members {n : Nat} {b c : M.Domain}
    (φ : UnarySchema n) (ρ : Env M n) (od : ∀ i, Ob_d b (ρ.bound i))
    (read : ∀ x, M.mem x c ↔ φ.denote ρ x) : Ob_d b c := by
  let ψ : UnarySchema n := ⟨closedₛ .forallE (.iff (.mem .newest (.bound 1))
    (pred_m φ (fun i => .bound ⟨i.val+2,by omega⟩) .newest))⟩
  have sat d : ψ.denote ρ d ↔ (∀ x, M.mem x d ↔ φ.denote ρ x) := by
    simp only [ψ,schema_read,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,pred_sat_l]
    rfl
  exact gh_larson_ob_unique_from_predicate Z ψ ρ od sat read
    (fun d hd => Z.1.eq_of_same_members d c (fun a => (hd a).trans (read a).symm))

include Z in
private theorem gh_larson_truth_cell_od {b X T H L F a c : M.Domain}
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (oa : M.IsOrdinal a)
    (cell : GhLarsonTruthCell Z X T H L F a c) : Ob_d b c := by
  let ρ := ghLarsonSyntaxEnv X T H L F a
  have od := gh_larson_syntax_env_od inputs (ob_ordinal_l Z b oa)
  rcases cell with pos|neg
  · let φ : UnarySchema 6 := ⟨closedₛ .conj (.mem .newest (.bound 1))
      (ghLarsonNodeSat_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest)⟩
    refine gh_larson_ob_set_from_members Z φ ρ od (fun x => (pos x).trans ?_)
    simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,ghLarsonNodeSat_sat_l Z Z.1]
    rfl
  · let φ : UnarySchema 6 := ⟨closedₛ .conj (.mem .newest (.bound 1)) (.neg
      (ghLarsonNodeSat_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest))⟩
    refine gh_larson_ob_set_from_members Z φ ρ od (fun x => (neg x).trans ?_)
    simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_neg_iff,ghLarsonNodeSat_sat_l Z Z.1]
    rfl

include Z in
private theorem gh_larson_union_cell_od {b κ X T H L F a c : M.Domain}
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (oκ : M.IsOrdinal κ) (tκ : M.MemberSubset T κ)
    (oa : M.IsOrdinal a) (cell : GhLarsonUnionCell Z X T H L F a c) : Ob_d b c := by
  let ρ := ghLarsonSyntaxEnv X T H L F a
  have od := gh_larson_syntax_env_od inputs (ob_ordinal_l Z b oa)
  rcases cell with allFalse|⟨v,vT,_,first⟩
  · let φ : UnarySchema 6 := ⟨closedₛ .conj (.mem .newest (.bound 1))
      (ghLarsonAllChildrenFalse_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) .newest)⟩
    refine gh_larson_ob_set_from_members Z φ ρ od (fun x => (allFalse x).trans ?_)
    simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      ghLarsonAllChildrenFalse_sat_l Z Z.1]
    rfl
  · let φ : UnarySchema 7 := ⟨closedₛ .conj (.mem .newest (.bound 2))
      (ghLarsonFirstTrueChild_m (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest)⟩
    let η := ρ.push v
    have od' : ∀ i, Ob_d b (η.bound i) := Fin.cases (ob_ordinal_l Z b (oκ.mem (tκ v vT))) od
    refine gh_larson_ob_set_from_members Z φ η od' (fun x => (first x).trans ?_)
    simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      ghLarsonFirstTrueChild_sat_l Z Z.1]
    rfl

include Z in
private theorem gh_larson_digit_cell_od {b w X i c : M.Domain}
    (ow : M.IsOmega w) (obX : Ob_d b X) (iw : M.mem i w)
    (cell : GhLarsonDigitCell w X i c) : Ob_d b c := by
  obtain ⟨n,nw,nc⟩ := cell
  let φ : UnarySchema 3 := ⟨closedₛ .conj (.mem .newest (.bound 1)) (rd_entry0_m (.bound 2) (.bound 3) .newest)⟩
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases i (fun _ => n)),fun _ => X⟩
  refine gh_larson_ob_set_from_members Z φ ρ (Fin.cases obX
    (Fin.cases (ob_ordinal_l Z b (ow.members_areOrdinals K i iw))
      (fun _ => ob_ordinal_l Z b (ow.members_areOrdinals K n nw)))) (fun x => (nc x).trans ?_)
  simp only [φ,schema_read,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
  rfl

include Z in
theorem gh_larson_local_cells_od {b w κ X T H L F S U P Q B : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (tκ : M.MemberSubset T κ)
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (family : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B)
    {c : M.Domain} (cu : M.mem c U) : Ob_d b c := by
  obtain ⟨Parts,inS,cp⟩ := (code.generators c).mp cu
  rcases (family.family Parts).mp inS with ⟨a,aT,ar⟩|⟨a,aT,_,_,ar⟩|⟨i,iw,ar⟩
  · exact gh_larson_truth_cell_od Z inputs (oκ.mem (tκ a aT)) ((ar c).mp cp).2
  · exact gh_larson_union_cell_od Z inputs oκ tκ (oκ.mem (tκ a aT)) ((ar c).mp cp).2
  · exact gh_larson_digit_cell_od Z ow inputs.reals iw ((ar c).mp cp).2

private set_predicate GhLarsonFiniteOD / ghLarsonFiniteOD_m (b H) in M :=
  ⟪(∀ a ∈ H, ob_sat_l(b,a)) → ob_sat_l(b,H)⟫

include Z in
theorem gh_larson_finite_family_od {b w H : M.Domain} (ow : M.IsOmega w) (hf : Finite_d J w H)
    (all : ∀ a, M.mem a H → Ob_d b a) : Ob_d b H := by
  let φ : UnarySchema 1 := ⟨closedₛ ghLarsonFiniteOD_m (.bound 1) .newest⟩
  let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
  have sat D : φ.denote ρ D ↔ GhLarsonFiniteOD b D := by
    simp only [φ,schema_read]
    exact ghLarsonFiniteOD_sat_l _ _ _
  apply ((sat H).mp (ZF.finite_ind_l J Z ow φ ρ ?_ ?_ H hf)) all
  · intro E zero
    let ψ : UnarySchema 0 := ⟨closedₛ .falsum⟩
    exact (sat E).mpr (fun _ => gh_larson_ob_set_from_members Z ψ ⟨Fin.elim0,fun _ => b⟩
      (fun i => i.elim0) (fun a => iff_of_false (zero a) (fun h => h)))
  · intro D a E _ ih add
    refine (sat E).mpr (fun allE => ?_)
    have obD := (sat D).mp ih (fun x xD => allE x ((add x).mpr (.inl xD)))
    have obA := allE a ((add a).mpr (.inr rfl))
    let ψ : UnarySchema 2 := ⟨closedₛ .disj (.mem .newest (.bound 1))
      (Formula.extensionalEq .newest (.bound 2))⟩
    let η : Env M 2 := ⟨Fin.cases D (fun _ => a),fun _ => b⟩
    refine gh_larson_ob_set_from_members Z ψ η (Fin.cases obD (fun _ => obA)) (fun x => (add x).trans ?_)
    simp only [ψ,schema_read,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl

theorem gh_larson_local_conditions_od {b w κ X T H L F S U P Q B : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (tκ : M.MemberSubset T κ)
    (inputs : GhLarsonSyntaxODInputs b X T H L F) (family : GhLarsonLocalFamily Z w X T H L F S)
    (code : GhLarsonPartitionForcing Z w X S U P Q B) {p : M.Domain} (pp : M.mem p P) : Ob_d b p := by
  obtain ⟨_,D,du,finite,meet⟩ := (code.conditions p).mp pp
  have dOD := gh_larson_finite_family_od Z ow finite
    (fun c cd => gh_larson_local_cells_od Z ow oκ tκ inputs family code (du c cd))
  let φ : UnarySchema 2 := ⟨closedₛ fi_meet_m (.bound 1) (.bound 2) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => D),fun _ => X⟩
  refine gh_larson_ob_unique_from_predicate Z φ ρ (Fin.cases inputs.reals (fun _ => dOD))
    (fun y => ?_) meet (fun y h => Z.1.eq_of_same_members y p (fun x => (h x).trans (meet x).symm))
  simp only [φ,schema_read]
  exact fi_meet_sat_l _ _ _ _

set_predicate GhLarsonConditionSyntax / ghLarsonConditionSyntax_m (X T H L F P Qp) in M using Z :=
  ⟪∃ b, GhLarsonSyntaxParameter(X,T,H,L,F,b) ∧ GhLarsonODSyntaxOrder(b,P,Qp)⟫

theorem gh_larson_condition_syntax_exists_unique {w κ X T H L F S U P Q B : M.Domain}
    (ow : M.IsOmega w) (oκ : M.IsOrdinal κ) (tκ : M.MemberSubset T κ)
    (family : GhLarsonLocalFamily Z w X T H L F S) (code : GhLarsonPartitionForcing Z w X S U P Q B) :
    ∃ Qp, GhLarsonConditionSyntax Z X T H L F P Qp ∧ M.IsSetCodedWellOrder J Qp P ∧
      ∀ Qp', GhLarsonConditionSyntax Z X T H L F P Qp' → Qp'=Qp := by
  obtain ⟨b,pack,unique⟩ := gh_larson_syntax_parameter_exists_unique Z X T H L F
  obtain ⟨Qp,order,well,one⟩ := gh_larson_od_syntax_order_exists_unique Z
    (fun _ hp => gh_larson_local_conditions_od Z ow oκ tκ (gh_larson_syntax_parameter_reads Z pack) family code hp)
  refine ⟨Qp,⟨b,pack,order⟩,well,?_⟩
  rintro Qp' ⟨b',pack',order'⟩
  exact one Qp' (unique b' pack' ▸ order')

#print axioms gh_larson_local_cells_od
#print axioms gh_larson_finite_family_od
#print axioms gh_larson_local_conditions_od
#print axioms gh_larson_condition_syntax_exists_unique
end UltimateL.Intro.RankMarker
