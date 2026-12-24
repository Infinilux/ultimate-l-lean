import UltimateL_WoodinGHSConstructibleDegrees

/-! A single fixed local formula gives a genuine ambient Replacement
over S-degrees. A degree object is an initial real trace, so belonging
to it is NOT the relation of representing it. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem larson_rel_congr {n d e : Nat} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env M d) (η : Env M e) (A : Term d) (B : Term e)
    (p : Fin n → Term d) (q : Fin n → Term e)
    (same : ∀ x, La_d (A.eval ρ) x ↔ La_d (B.eval η) x)
    (env : ∀ i, (p i).eval ρ = (q i).eval η) :
    Formula.satisfies ρ (la_rel_m φ A p) ↔ Formula.satisfies η (la_rel_m φ B q) := by
  have bind {n d e : Nat} (ψ : Formula 1 n) (cl : ψ.FreeClosed)
      (ρ : Env M d) (η : Env M e) (p : Fin n → Term d) (q : Fin n → Term e)
      (env : ∀ i, (p i).eval ρ = (q i).eval η) :
      Formula.satisfies ρ (ψ.bind p) ↔ Formula.satisfies η (ψ.bind q) :=
    (Formula.satisfies_bind ..).trans
      ((lr_env_congr_l ψ cl _ _ env).trans (Formula.satisfies_bind ..).symm)
  induction φ generalizing d e <;> simp only [Definitional.Formula.FreeClosed] at closed
  case falsum => simp only [la_rel_m,Formula.satisfies_falsum_iff]
  case truth => simp only [la_rel_m,Formula.satisfies_truth_iff]
  case mem a b => exact bind (.mem a b) closed ρ η p q env
  case atom r hr t => exact bind (.atom r hr t) closed ρ η p q env
  case neg φ ih => exact not_congr (ih closed ρ η A B p q same env)
  case conj a b ia ib =>
    exact and_congr (ia closed.1 ρ η A B p q same env) (ib closed.2 ρ η A B p q same env)
  case disj a b ia ib =>
    exact or_congr (ia closed.1 ρ η A B p q same env) (ib closed.2 ρ η A B p q same env)
  case imp a b ia ib =>
    exact imp_congr (ia closed.1 ρ η A B p q same env) (ib closed.2 ρ η A B p q same env)
  case iff a b ia ib =>
    exact iff_congr (ia closed.1 ρ η A B p q same env) (ib closed.2 ρ η A B p q same env)
  case existsE φ ih | forallE φ ih =>
    have tr x := ih closed (ρ.push x) (η.push x) A.weaken B.weaken
      (Fin.cases .newest (fun i => (p i).weaken)) (Fin.cases .newest (fun i => (q i).weaken))
      (fun a => by simpa only [Definitional.Term.eval_weaken] using same a)
      (Fin.cases rfl (fun i => by
        simpa only [Fin.cases_succ,Definitional.Term.eval_weaken] using env i))
    first
    | simp only [la_rel_m,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,la_sat_l K,
        Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
      exact exists_congr fun x => and_congr (same x) (tr x)
    | simp only [la_rel_m,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,la_sat_l K,
        Definitional.Term.eval_weaken,Definitional.Term.eval_newest]
      exact forall_congr' fun x => imp_congr (same x) (tr x)

/-- The fixed local unary formula, guarded by membership of its output
in the same relative class. Its other parameters are passed unchanged. -/
noncomputable def ghLarsonAtClassSchema {n : Nat} (φ : UnarySchema n) : BinarySchema n where
  code := closedₛ[by
    simp only [Definitional.Formula.FreeClosed]
    refine ⟨la_m_freeClosed _ _ rfl rfl,la_rel_closed_l _ φ.code.closed _ _ rfl ?_⟩
    exact Fin.cases rfl (fun _ => rfl)] .conj (la_m (.bound 1) .newest)
      (la_rel_m φ.code.erase (.bound 1) (Fin.cases .newest (fun i => .bound ⟨i.val+2,by omega⟩)))

include Z in
theorem gh_larson_class_value_congr {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    {A B t : M.Domain} (same : ∀ x, La_d A x ↔ La_d B x) :
    (ghLarsonAtClassSchema φ).denote ρ A t ↔ (ghLarsonAtClassSchema φ).denote ρ B t := by
  simp only [ghLarsonAtClassSchema,schema_eval,Formula.satisfies_conj_iff,la_sat_l K]
  refine and_congr (same t) (larson_rel_congr Z _ φ.code.closed _ _ _ _ _ _ ?_ ?_)
  · exact same
  · exact Fin.cases rfl (fun _ => rfl)

include Z in
theorem gh_larson_class_value_iff {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    {A t : M.Domain} (tr : M.TransitiveSet A) (inc : ∀ i, La_d A (ρ.bound i)) :
    (ghLarsonAtClassSchema φ).denote ρ A t ↔
      ∃ h : La_d A t, φ.denote
        (⟨fun i => ⟨ρ.bound i,inc i⟩,fun _ => ⟨A,la_seed_l A (ZF.models_kpi_l Z)⟩⟩ :
          Env (la_model_l A (ZF.models_kpi_l Z)) n) ⟨t,h⟩ := by
  let η : Env (la_model_l A (ZF.models_kpi_l Z)) n :=
    ⟨fun i => ⟨ρ.bound i,inc i⟩,fun _ => ⟨A,la_seed_l A (ZF.models_kpi_l Z)⟩⟩
  simp only [ghLarsonAtClassSchema,schema_eval,Formula.satisfies_conj_iff,la_sat_l K]
  constructor
  · rintro ⟨ht,truth⟩
    refine ⟨ht,(UnarySchema.denote_iff φ η ⟨t,ht⟩).mpr ?_⟩
    exact (la_rel_sat_l (ZF.models_kpi_l Z) A tr _ φ.code.closed (η.push ⟨t,ht⟩) _ (.bound 1) _ rfl
      (Fin.cases rfl (fun _ => rfl))).mp truth
  · rintro ⟨ht,truth⟩
    refine ⟨ht,(la_rel_sat_l (ZF.models_kpi_l Z) A tr _ φ.code.closed (η.push ⟨t,ht⟩) _ (.bound 1) _ rfl
      (Fin.cases rfl (fun _ => rfl))).mpr ?_⟩
    exact (UnarySchema.denote_iff φ η ⟨t,ht⟩).mp truth

variable {n : Nat} (φ : UnarySchema n) in
set_predicate GhLarsonDegreeValue / ghLarsonDegreeValue_m (v:assign[n] S R d t) in M using Z.1, K, φ :=
  ⟪∃ x ∈ R, GhSDegree(S,R,x,d) ∧ ∃ p A, pair_sat_l(p,S,x) ∧ tc_sat_l(p,A) ∧
    binary_pred_sat_l[ghLarsonAtClassSchema φ] (v,A,t)⟫

include Z in
theorem gh_larson_degree_value_iff {n : Nat} (φ : UnarySchema n) (ρ : Env M n)
    {S R x d A t : M.Domain} (xr : M.mem x R) (dx : GhSDegree S R x d)
    (seed : Seed (M:=M) S x A) :
    GhLarsonDegreeValue φ ρ S R d t ↔ (ghLarsonAtClassSchema φ).denote ρ A t := by
  constructor
  · rintro ⟨y,yr,dy,p,B,hp,hB,val⟩
    exact (gh_larson_class_value_congr Z φ ρ
      ((gh_s_degree_is_same_model Z yr xr dy dx ⟨p,hp,hB⟩ seed).mp rfl)).mp val
  · intro val
    obtain ⟨p,hp,hA⟩ := seed
    exact ⟨x,xr,dx,p,A,hp,hA,val⟩

noncomputable def ghLarsonDegreeValueSchema {n : Nat} (φ : UnarySchema n) : BinarySchema (n+2) where
  code := closedₛ ghLarsonDegreeValue_m φ (fun i => .bound ⟨i.val+4,by omega⟩) (.bound 3) (.bound 2)
    (.bound 1) .newest

include Z in
theorem gh_larson_degree_value_schema_sat {n : Nat} (φ : UnarySchema n) (ρ : Env M n) (S R d t : M.Domain) :
    (ghLarsonDegreeValueSchema φ).denote ((ρ.push S).push R) d t ↔
      GhLarsonDegreeValue φ ρ S R d t := by
  simp only [ghLarsonDegreeValueSchema,schema_eval]
  exact ghLarsonDegreeValue_sat_l Z φ Z _ _ _ _ _ _

include Z in
/-- The local existence/uniqueness may be supplied at any representative
of the appropriate degree. No uniform selection of such representatives
or of inner witnesses occurs in the resulting internal function. -/
theorem gh_larson_collect_degree_values {n : Nat} (φ : UnarySchema n) (ρ : Env M n) {S R D : M.Domain}
    (each : ∀ d, M.mem d D → ∃ x A, M.mem x R ∧ GhSDegree S R x d ∧ Seed (M:=M) S x A ∧
      ∃ t, (ghLarsonAtClassSchema φ).denote ρ A t ∧
        ∀ s, (ghLarsonAtClassSchema φ).denote ρ A s → s=t) :
    ∃ Y F, Fn0_d D Y F ∧ ∀ d t, Rd_entry_d d t F ↔ M.mem d D ∧ GhLarsonDegreeValue φ ρ S R d t := by
  let ψ := ghLarsonDegreeValueSchema φ
  let ρ' := (ρ.push S).push R
  have all d (dd : M.mem d D) : ∃ t, ψ.denote ρ' d t := by
    obtain ⟨x,A,xr,dx,seed,t,ok,_⟩ := each d dd
    exact ⟨t,(gh_larson_degree_value_schema_sat Z φ ρ S R d t).mpr
      ((gh_larson_degree_value_iff Z φ ρ xr dx seed).mpr ok)⟩
  have uni d (dd : M.mem d D) t u (dt : ψ.denote ρ' d t) (du : ψ.denote ρ' d u) : t=u := by
    obtain ⟨x,A,xr,dx,seed,v,_,unique⟩ := each d dd
    have tr (s : M.Domain) := (gh_larson_degree_value_schema_sat Z φ ρ S R d s).trans
      (gh_larson_degree_value_iff Z φ ρ xr dx seed)
    exact (unique t ((tr t).mp dt)).trans (unique u ((tr u).mp du)).symm
  obtain ⟨Y,range⟩ := ZF.collection_exists_d Z ψ ρ' D all
  obtain ⟨F,ff,read⟩ := ZF.exists_setFunctionFromTo_of_denote Z J ψ ρ' (target:=Y) all uni
    (fun d t dd dt => by
      obtain ⟨u,uy,du⟩ := range d dd
      exact (uni d dd t u dt du).symm ▸ uy)
  exact ⟨Y,F,fn0_of_function_l K ff,fun d t => (read d t).trans
    (and_congr_right fun _ => gh_larson_degree_value_schema_sat Z φ ρ S R d t)⟩

#print axioms gh_larson_class_value_iff
#print axioms gh_larson_collect_degree_values
end UltimateL.Intro.RankMarker
