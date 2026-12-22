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


/-- A single common AD model omits a real from the HODs of all previously
chosen representatives. A capture of that real lies above the target A.
The selected bounded witness must lie outside L(A,ℝ), or it can be
replayed in the corresponding representative's HOD. -/
theorem finite_local_generator (M : Structure.{0}) (C : M.Models ZFC)
    (count : ∃ e : Nat → M.Domain, Function.Surjective e)
    (ult : Ultimate (ZFC.models_zf_l C)) {w R Γ A : M.Domain}
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ)
    (hA : M.mem A Γ) (pair : WoodinPairAD) (capture : WoodinPointwise)
    (basis : RealParameterBasis) (L : List Test)
    (defines : ∀ S, ReflectSeed (ZFC.models_zf_l C) S →
      ∃ φ, φ ∈ L ∧ (relativeModel (ZFC.models_zf_l C) S).SatisfiesSentence (statement φ)) :
    ∃ B T, M.MemberSubset B R ∧ LocalOD (ZFC.models_zf_l C) R Γ B ∧
      Seed (M := M) B R T ∧ La_d T A := by
  let Z := ZFC.models_zf_l C
  obtain ⟨S,s⟩ := seed_exists Z A R
  obtain ⟨E,W,hE,e,aW,represent⟩ := representatives Z real good hA L
  obtain ⟨_,V,v,eV,_,ad⟩ := pair M C count ult.woodins real good hE hE
  obtain ⟨x,hx,miss⟩ := omitted Z real v ad
  obtain ⟨D,U,hD,d,z,zx⟩ := capture M C count ult real good x hx
  obtain ⟨sd,ud⟩ := (good D).mp hD
  have outD : ¬La_d S D := by
    intro h
    exact miss D U sd d ⟨z,zx⟩
      (subsets Z e v eV D (subsets Z s e aW D h))
  obtain ⟨_,K,k,ak,dk,det⟩ := pair M C count ult.woodins real good hA hD
  have sa := ((good A).mp hA).1
  have aU : La_d U A :=
    recover Z real s d d k ak dk det sa sd (d.contains_left Z) outD
  have seedD : ReflectSeed Z U := by
    obtain ⟨p,hp,ht⟩ := d
    exact ⟨w,R,D,p,real,sd,ud,hp,ht⟩
  obtain ⟨φ,φL,test⟩ := defines U seedD
  let ZU := la_model_zf_l U Z d.transitive
  let j := la_inner_l Z d.transitive
  obtain ⟨ω,hω⟩ := Wadge.reflect_reals Z ZU j (r := d.real Z) real
  have zR : (relativeModel Z U).mem z.val (d.real Z) := by
    change M.mem z.val.val R
    rw [zx]
    exact hx
  have existsB := ((statement_iff ZU φ).mp test ω (d.real Z) hω z.val zR).mp
    (hod_od_l z.property)
  obtain ⟨b,sub,hb,ob⟩ := basis M C ult.woodins seedD d.transitive hω φ z.val zR existsB
  have subB : M.MemberSubset b.val R := (image_subset_iff_l _ j.inj j.full).mpr sub
  have eqω := real.1.eq_l Z.1 (image_omega_kp_l Subtype.val j.inj j.full ZU (ZF.modelsKP Z) hω.1)
  have hk := (absolute j φ ω (d.real Z) z.val b).mp hb
  rw [←eqω,zx] at hk
  obtain ⟨D',U',above,dW⟩ := represent φ φL ⟨D,U,hD,d,aU,test⟩
  obtain ⟨hD',d',aU',test'⟩ := above
  have outB : ¬La_d S b.val := by
    intro h
    obtain ⟨z',hz'⟩ := replay Z real hx s subB h hk d' aU' test'
    exact miss D' U' ((good D').mp hD').1 d' ⟨z',hz'⟩ (subsets Z e v eV D' dW)
  obtain ⟨T,t⟩ := seed_exists Z b.val R
  exact ⟨b.val,T,subB,⟨D,U,hD,d,z.val,b,zR,rfl,ob⟩,t,
    recover Z real s d t k ak dk det sa subB b.property outB⟩

/-- The finite-test proof of Remark 4.4. The two local principles remain
explicit hypotheses; the argument does not require a single test to work
in all models or a basis consisting of universally Baire sets. -/
theorem choice_of_pair_finite (pair : WoodinPairAD) (capture : WoodinPointwise)
    (defs : LocalDefinitions) (basis : RealParameterBasis) : WoodinChoice := by
  obtain ⟨L,tests⟩ := finite_definitions defs
  intro M C count ult w R Γ real good
  let Z := ZFC.models_zf_l C
  obtain ⟨S,s⟩ := seed_exists Z Γ R
  let W := la_model_zf_l S Z s.transitive
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP W)).total (s.real Z) (WeakCollapse.gamma Z s)
  have sep : ThetaSeparates Z R Γ := pair.wadge.theta M C count ult.woodins real good
  refine ⟨S,flip s,choice_of_local Z real good s sep ?_
    (ob_pair_components_l W p (ob_parameter_l W p) hp).2 ?_⟩
  · intro A hA
    exact finite_local_generator M C count ult real good hA pair capture basis L
      (tests M C ult.woodins)
  · intro x hx
    exact RelativeCode.ob_of_capture Z W (la_inner_l Z s.transitive) hp hx sep
      (capture M C count ult real good x.val hx)

theorem choice_of_ad_finite (ad : WoodinAD) (capture : WoodinPointwise)
    (defs : LocalDefinitions) (basis : RealParameterBasis) : WoodinChoice :=
  choice_of_pair_finite ad.pair capture defs basis

open Lean in
run_cmd do
  for n in [``finite_local_generator, ``choice_of_pair_finite, ``choice_of_ad_finite] do
    if (← Lean.collectAxioms n).contains ``sorryAx then
      throwError "Incomplete proof of {n}"

end UltimateL.Intro.Remark44.Bounded

#print axioms UltimateL.Intro.Remark44.Bounded.finite_definitions
#print axioms UltimateL.Intro.Remark44.Bounded.representatives
#print axioms UltimateL.Intro.Remark44.Bounded.replay

#print axioms UltimateL.Intro.Remark44.Bounded.finite_local_generator
#print axioms UltimateL.Intro.Remark44.Bounded.choice_of_pair_finite
#print axioms UltimateL.Intro.Remark44.Bounded.choice_of_ad_finite
