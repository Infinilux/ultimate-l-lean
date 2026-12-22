import UltimateL_WoodinRemarkGame
import UltimateL_Intro_Compactness

/-!
We use compactness only for the choice of a defining formula. The reals,
ordinal definitions and game strategies are always those of the model.
-/

namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing Wadge
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
variable {w R Γ A S : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def reverseSlots (i : Fin 4) : Term 4 := [.bound 3,.bound 2,.bound 1,.newest].get i

noncomputable def statement (φ : Test) : Sentence :=
  Sentence.ofFormula (.forallE (.forallE (.imp (baire_m (𝒞 := kpair_convention_l) (.bound 1) .newest)
    (Formula.forallMem .newest (.iff (od_m .newest)
      (.existsE (.conj (Formula.subset .newest (.bound 2)) (φ.matrix.bind reverseSlots))))))))
    (by
      have cl := (Definitional.Formula.freeClosed_bind_iff_of_closed reverseSlots
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))) _).mpr φ.closed
      exact ⟨baire_m_freeClosed _ _ rfl rfl,(Formula.forallMem_freeClosed ..).mpr
        ⟨rfl,od_m_freeClosed _ rfl,(Formula.subset_freeClosed_iff ..).mpr ⟨rfl,rfl⟩,cl⟩⟩)

theorem statement_iff (φ : Test) :
    M.SatisfiesSentence (statement φ) ↔
    ∀ w R, Baire_d I w R → Defines (M := M) φ w R := by
  obtain ⟨a⟩ := M.nonempty
  rw [← sat_at (statement φ) (fun _ => a)]
  simp only [statement, Sentence.ofFormula, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, baire_sat_l I Z.1, Formula.satisfies_forallMem_iff,
    Formula.satisfies_iff_iff, od_sat_l, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_subset_iff,Formula.satisfies_bind]
  unfold Defines
  apply forall_congr'
  intro v
  apply forall_congr'
  intro r
  apply imp_congr_right
  intro _
  apply forall_congr'
  intro x
  apply imp_congr_right
  intro _
  apply iff_congr Iff.rfl
  apply exists_congr
  intro b
  apply and_congr_right
  intro _
  unfold Holds
  apply Formula.closed_env_l _ φ.closed
  exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

noncomputable def excludedBody (ψ φ : Sentence) : Formula 1 1 :=
  .conj reflectSeed_m (.conj (ψ.formula.bind Fin.elim0)
    (.neg (rel jensenClass φ.formula .newest Fin.elim0)))

theorem excludedClosed (ψ φ : Sentence) : (excludedBody ψ φ).FreeClosed :=
  ⟨reflectSeed_m_freeClosed,
    (Definitional.Formula.freeClosed_bind_iff_of_closed Fin.elim0 (fun i => i.elim0) _).mpr
      ψ.freeClosed,rel_sentence_closed jensenClass φ⟩

noncomputable def reject (ψ φ : Sentence) : Intro.Test :=
  closedₛ[excludedClosed ψ φ] excludedBody ψ φ

theorem reject_iff (ψ φ : Sentence) (S : M.Domain) :
    Intro.Holds (M := M) (reject ψ φ) S ↔ M.SatisfiesSentence ψ ∧ ReflectSeed Z S ∧
      ¬(relativeModel Z S).SatisfiesSentence φ := by
  let ρ : Env M 1 := ⟨fun _ => S,fun _ => S⟩
  have h : Formula.satisfies ρ (ψ.formula.bind Fin.elim0) ↔ M.SatisfiesSentence ψ := by
    rw [Formula.satisfies_bind]
    exact (Formula.closed_env_l _ ψ.freeClosed (η := ⟨Fin.elim0,ρ.free⟩)
      (funext (fun i => i.elim0))).trans (sat_at _ _)
  have read (hs : ReflectSeed Z S) : Formula.satisfies ρ
      (rel jensenClass φ.formula .newest Fin.elim0) ↔
        (relativeModel Z S).SatisfiesSentence φ := by
    obtain ⟨_,_,_,_,_,_,_,_,t⟩ := hs
    exact (jensen_class Z t.1).sentence φ ρ .newest rfl
  simp only [Intro.Holds,reject,schema_eval]
  change Formula.satisfies ρ (excludedBody ψ φ) ↔ _
  rw [excludedBody,Formula.satisfies_conj_iff,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff]
  constructor
  · rintro ⟨s,p,n⟩
    have hs : ReflectSeed Z S := (ReflectSeed_sp_rule Z ρ).mp s
    exact ⟨h.mp p,hs,fun yes => n ((read hs).mpr yes)⟩
  · rintro ⟨p,s,n⟩
    exact ⟨(ReflectSeed_sp_rule Z ρ).mpr s,h.mpr p,fun yes => n ((read s).mp yes)⟩

noncomputable def exclude (φ : Test) := reject Axioms.woodin_proper (statement φ)

theorem exclude_iff (φ : Test) (S : M.Domain) :
    Intro.Holds (M := M) (exclude φ) S ↔ Wd_proper_d I ∧ ReflectSeed Z S ∧
      ¬(relativeModel Z S).SatisfiesSentence (statement φ) :=
  (reject_iff Z Axioms.woodin_proper (statement φ) S).trans
    (and_congr (wd_proper_axiom_sat_l I Z.1) Iff.rfl)

/-- Each local model may have its own lightface definition of OD on reals. -/
def LocalDefinitions : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), Wd_proper_d (pairs C) →
    ∀ S, ReflectSeed (ZFC.models_zf_l C) S →
      ∃ φ, (relativeModel (ZFC.models_zf_l C) S).SatisfiesSentence (statement φ)

/-- The set of parameters need not be well ordered. Compactness is
applied with a single marked seed, shared by every failed test. -/
theorem finite_definitions (defs : LocalDefinitions) :
    ∃ L : List Test, ∀ (V : Structure.{0}) (C : V.Models ZFC), Wd_proper_d (pairs C) →
      ∀ S, ReflectSeed (ZFC.models_zf_l C) S → ∃ φ, φ ∈ L ∧
        (relativeModel (ZFC.models_zf_l C) S).SatisfiesSentence (statement φ) := by
  classical
  apply Classical.byContradiction
  intro none
  let P (q : Intro.Test) := ∃ φ, q = exclude φ
  let dummy : Test := ⟨.mem .newest .newest,.mem ..,rfl,rfl⟩
  let f (q : Intro.Test) := if h : P q then Classical.choose h else dummy
  have hf q (h : P q) : q = exclude (f q) := by
    simp only [f,dite_eq_left h]
    exact Classical.choose_spec h
  have fin (L : List Intro.Test) (sub : ∀ q, q ∈ L → P q) :
      ∃ M : Structure.{0}, M.Models ZFC ∧ ∃ a, ∀ q, q ∈ L → Intro.Holds (M := M) q a := by
    apply Classical.byContradiction
    intro bad
    apply none
    refine ⟨L.map f,?_⟩
    intro V C pc S hs
    apply Classical.byContradiction
    intro fail
    apply bad
    refine ⟨V,C,S,?_⟩
    intro q hq
    rw [hf q (sub q hq)]
    exact (exclude_iff (ZFC.models_zf_l C) (f q) S).mpr
      ⟨pc,hs,fun sat => fail ⟨f q,List.mem_map.mpr ⟨q,hq,rfl⟩,sat⟩⟩
  obtain ⟨V,C,S,all⟩ := parameter_compactness P fin
  have miss φ := (exclude_iff (ZFC.models_zf_l C) φ S).mp (all _ ⟨φ,rfl⟩)
  obtain ⟨φ,hφ⟩ := defs V C (miss dummy).1 S (miss dummy).2.1
  exact (miss φ).2.2 hφ

/-- A common upper bound in the UB family, without an appeal to
the closure of that family under arbitrary relative constructibility. -/
theorem join (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    {B} (a : M.mem A Γ) (b : M.mem B Γ) :
    ∃ E U, M.mem E Γ ∧ Seed (M := M) E R U ∧ La_d U A ∧ La_d U B := by
  obtain ⟨z,zero,hz⟩ := real.1.1.1
  obtain ⟨d,sd,hd⟩ := real.1.1.2 z hz
  have ne : z ≠ d := fun eq => zero z (eq.symm ▸ sd.predecessor_mem)
  obtain ⟨E,tag⟩ := tagged_exists Z w z d R A B
  obtain ⟨U,u⟩ := seed_exists Z E R
  exact ⟨E,U,tag.mem Z real good hz hd a b,u,
    tag.parameters Z real u zero hz hd ne ((good A).mp a).1 ((good B).mp b).1⟩

def Above (R Γ A : M.Domain) (φ : Test) (D U : M.Domain) : Prop :=
  M.mem D Γ ∧ Seed (M := M) D R U ∧ La_d U A ∧
    (relativeModel Z U).SatisfiesSentence (statement φ)

/-- One representative of each relevant definition suffices. The proof
uses finite choice outside the structure, with no enumeration of Γ. -/
theorem representatives (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (hA : M.mem A Γ) (L : List Test) :
    ∃ E U, M.mem E Γ ∧ Seed (M := M) E R U ∧ La_d U A ∧
      ∀ φ, φ ∈ L → (∃ D Y, Above Z R Γ A φ D Y) →
        ∃ D Y, Above Z R Γ A φ D Y ∧ La_d U D := by
  induction L with
  | nil =>
    obtain ⟨S,s⟩ := seed_exists Z A R
    exact ⟨A,S,hA,s,s.contains_left Z,fun _ h => (List.not_mem_nil h).elim⟩
  | cons φ L ih =>
    obtain ⟨E,U,hE,u,a,rest⟩ := ih
    by_cases has : ∃ D Y, Above Z R Γ A φ D Y
    · obtain ⟨D,Y,d⟩ := has
      obtain ⟨K,T,hK,t,e',d'⟩ := join Z real good hE d.1
      refine ⟨K,T,hK,t,subsets Z u t e' A a,?_⟩
      intro ψ hψ yes
      rcases List.mem_cons.mp hψ with rfl | h
      · exact ⟨D,Y,d,d'⟩
      obtain ⟨B,J,b,b'⟩ := rest ψ h yes
      exact ⟨B,J,b,subsets Z u t e' B b'⟩
    · refine ⟨E,U,hE,u,a,?_⟩
      intro ψ hψ yes
      rcases List.mem_cons.mp hψ with rfl | h
      · exact (has yes).elim
      exact rest ψ h yes

/-- A witness selection principle for a single set of reals with a real
parameter. No scales for arbitrary set parameters are assumed here. -/
def RealParameterBasis : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), Wd_proper_d (pairs C) →
    ∀ {S}, ReflectSeed (ZFC.models_zf_l C) S →
      let Z := ZFC.models_zf_l C
      ∀ (tr : V.TransitiveSet S) {v r},
        Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z tr))) v r →
          ∀ φ, Basis (M := relativeModel Z S) φ v r

theorem recover (real : Baire_d I w R) {D U B Y K E : M.Domain}
    (s : Seed (M := M) A R S) (d : Seed (M := M) D R U)
    (b : Seed (M := M) B R Y) (k : Seed (M := M) E R K)
    (ak : La_d K A) (dk : La_d K D)
    (ad : (relativeModel Z K).SatisfiesSentence Axioms.ad_axiom)
    (sa : M.MemberSubset A R) (sb : M.MemberSubset B R)
    (bd : La_d U B) (out : ¬La_d S B) : La_d Y A := by
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l I Z real.1 w
  have wk := la_model_zf_l K Z k.transitive
  let b' : (relativeModel Z K).Domain := ⟨B,subsets Z d k dk B bd⟩
  have alt Q (hQ : La_d S Q) : Alternative (M := M) R F B Q :=
    alternative_of_inner_ad Z wk (la_inner_l Z k.transitive) (r := k.real Z) real finite
      ((ad_axiom_sat_l (ZF.modelsKP wk)).mp ad) b' ⟨Q,subsets Z s k ak Q hQ⟩
  obtain ⟨_,_,cover⟩ := cover_of_alternative Z s b real finite sb alt out
  exact cover.param_mem Z s b sa

/-- A bounded witness in the base would put x in the HOD of a previously
chosen representative. This only needs correctness of φ there. -/
theorem replay {x B D Y : M.Domain} (real : Baire_d I w R) (hx : M.mem x R)
    (s : Seed (M := M) A R S) (sb : M.MemberSubset B R) (ba : La_d S B)
    {φ : Test} (ok : Holds (M := M) φ w R x B) (d : Seed (M := M) D R Y)
    (ay : La_d Y A) (sat : (relativeModel Z Y).SatisfiesSentence (statement φ)) :
    ∃ z : (relativeHOD Z d.transitive).Domain, z.val.val = x := by
  let W := la_model_zf_l Y Z d.transitive
  let L := relativeModel Z Y
  have j := la_inner_l Z d.transitive
  obtain ⟨v,hv⟩ := reflect_reals Z W j (r := d.real Z) real
  obtain ⟨y,hy,ey⟩ := (j.full (d.real Z) x).mp hx
  let b : L.Domain := ⟨B,subsets Z s d ay B ba⟩
  have eq := real.1.eq_l Z.1 (image_omega_kp_l Subtype.val j.inj j.full W (ZF.modelsKP Z) hv.1)
  have inside : Holds (M := L) φ v (d.real Z) y b := by
    apply (absolute j φ v (d.real Z) y b).mpr
    rw [← eq,ey]
    exact ok
  have defn := (statement_iff W φ).mp sat v (d.real Z) hv
  have od := (defn y hy).mpr ⟨b,fun z hz => sb z.val hz,inside⟩
  have fn := fn0_of_function_l (ZF.modelsKP W) ((hv.2 y).mp hy)
  exact ⟨⟨y,(hod_iff_od_real W hv.1 fn).mpr od⟩,ey⟩

end UltimateL.Intro.Remark44.Bounded

#print axioms UltimateL.Intro.Remark44.Bounded.finite_definitions
#print axioms UltimateL.Intro.Remark44.Bounded.representatives
#print axioms UltimateL.Intro.Remark44.Bounded.replay
