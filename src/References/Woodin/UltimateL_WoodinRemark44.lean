import UltimateL_Intro_RealOD
import YesMetaZFC.SetTheory.InnerModel.Relative.SingletonOrdinal
import UltimateL_Intro_WeakQuery
import YesMetaZFC.SetTheory.InnerModel.HOD.Parameters
import Lean.Util.CollectAxioms

/-!
# Woodin, IMS 2019, Remark 4.4

We distinguish the internal choice assertion from the strict inclusion used
by Poveda. All ordinals, codes, functions and choice sets are internal. The
family Γ is computed in the ambient model, even when used as a parameter
in the relative model.
-/

namespace UltimateL.Intro.Remark44
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing WeakCollapse
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}
variable (Z : M.Models ZF) {w R Γ S : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem flip {A B : M.Domain} (s : Seed (M := M) A B S) : Seed (M := M) B A S := by
  obtain ⟨q,h,t⟩ := s
  exact ⟨q,fun x => (h x).trans or_comm,t⟩

include Z in
/-- A single fixed parameter is enough. This argument works in ZF, including
models with externally ill-founded ordinals. -/
theorem choice_of_ob {p : M.Domain} (all : ∀ x, Ob_d (M := M) p x) :
    M.SatisfiesSentence Axioms.choice :=
  (ja_ob_zfc_l Z p all).2 _ .choice

theorem ob_of_code {p g E q x : M.Domain} (hg : Ob_d (M := M) p g)
    (he : Ob_d (M := M) p E) (h : OneCode Z g E q x) : Ob_d (M := M) p x := by
  obtain ⟨t,ht,ev⟩ := h
  exact ob_trans_l Z (ob_pair_l Z p hg he ht) ((ob_code_l I Z).mpr ⟨q,ev⟩)

include Z in
theorem ob_of_enum {g μ f : M.Domain} (ord : M.IsOrdinal μ)
    (fn : M.IsSetFunctionFromTo I f μ g) (onto : M.IsSetSurjectiveOnto I f μ g) :
    ∀ y, M.mem y g → Ob_d (M := M) f y := by
  intro y hy
  obtain ⟨i,hi,e⟩ := onto y hy
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => f),fun _ => f⟩
  let φ : UnarySchema 2 := {code := closedₛ Formula.orderedPairMem kpair_convention_l (.bound 1) .newest (.bound 2)}
  exact ob_closed_l Z f φ ρ (Fin.cases (ob_ordinal_l Z f (ord.mem hi))
    (fun _ => ob_parameter_l Z f)) (fun x => by
      simp only [schema_eval,φ,Formula.satisfies_orderedPairMem_iff I]
      exact ⟨fun a => fn.1.2 i x y a e,fun eq => eq.symm ▸ e⟩)

section Relative
variable (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "g" => gamma Z s
include real good s

theorem choice_of_gamma {p : L.Domain} (fixed : Ob_d (M := L) p g)
    (all : ∀ E, L.mem E g → Ob_d (M := L) p E) :
    L.SatisfiesSentence Axioms.choice := by
  apply choice_of_ob W (p := p)
  intro x
  obtain ⟨E,hE,_,_,code⟩ := internal_single Z real good s x
  exact ob_of_code W fixed (all E hE) code

/-- Exact criterion. One UB set B, together with the family Γ as a fixed
parameter, suffices to define every member of Γ from ordinals. In the
forward direction B is obtained by compressing an internal enumeration. -/
theorem choice_iff_one_parameter :
    L.SatisfiesSentence Axioms.choice ↔
      ∃ B p : L.Domain, L.mem B g ∧ KPair_d L p g B ∧
        ∀ E, L.mem E g → Ob_d (M := L) p E := by
  constructor
  · intro ac
    have C : L.Models ZFC := by
      refine ⟨(W).1,fun a ha => ?_⟩
      cases ha with
      | zf h => exact (W).2 a h
      | choice => exact ac
    obtain ⟨μ,f,ord,fn,onto⟩ := ZFC.ordinal_enum_l C (pairs C) g
    obtain ⟨B,hB,q,_,p,hp,ev⟩ := internal_single Z real good s f
    have defin := (ob_code_l (pairs C) W).mpr ⟨q,ev⟩
    exact ⟨B,p,hB,hp,fun E h => ob_trans_l W defin (ob_of_enum W ord fn onto E h)⟩
  · rintro ⟨B,p,_,hp,all⟩
    exact choice_of_gamma Z real good s (ob_pair_components_l W p (ob_parameter_l W p) hp).1 all
end Relative

/-! The result of the local definition need not be a real. Its membership
in the chosen domain must be checked before evaluating the relativization.
Without that guard the uniqueness argument for a set of reals would fail. -/
namespace Local

set_predicate Generates / generates_m (R Γ B T) in M using Z.1 :=
  ⟪B ∈ Γ ∧ ∃ h, pair_sat_l(h,B,R) ∧ tc_sat_l(h,T)⟫

noncomputable def goal : Formula 1 5 :=
  .conj (theta_m (.bound 0) (.bound 1))
    (ob_eval_m (.bound 2) (.bound 3) (.bound 4))

theorem goal_closed : goal.FreeClosed :=
  ⟨theta_m_freeClosed _ _ rfl rfl,ob_eval_m_freeClosed _ _ _ rfl rfl rfl⟩

/-- The stack is T, B, y, R, Γ, θ, q, r. -/
def args (i : Fin 5) : Term 8 :=
  [.bound 3,.bound 5,.bound 6,.bound 7,.bound 2].get i

noncomputable def test : Formula 1 8 := rel jensenClass goal .newest args

theorem test_closed : test.FreeClosed :=
  rel_closed jensenClass goal goal_closed _ _ rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0))))))

noncomputable def formula : UnarySchema 5 :=
  ⟨closedₛ[⟨generates_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
    guard_closed _ _ _ rfl rfl,test_closed⟩]
    .existsE (.existsE (.conj (generates_m (.bound 3) (.bound 4) (.bound 1) .newest)
      (.conj (guard_m jensenClass .newest (.bound 2)) test)))⟩

def env (R Γ θ q r : M.Domain) : Env M 5 :=
  ⟨fun i => [R,Γ,θ,q,r].get i,fun _ => R⟩

def Reads (R Γ θ q r y B T : M.Domain) : Prop :=
  Member (M := M) jensenClass T y ∧
    Formula.satisfies ((((env (M := M) R Γ θ q r).push y).push B).push T) test

include Z in
theorem read (R Γ θ q r y : M.Domain) :
    formula.denote (env (M := M) R Γ θ q r) y ↔
      ∃ B T, (M.mem B Γ ∧ Seed (M := M) B R T) ∧ Reads (M := M) R Γ θ q r y B T := by
  simp only [formula,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    generates_sat_l Z,guard_sat]
  rfl

theorem reads_iff (W : N.Models ZF) {R Γ θ q r y B T : M.Domain}
    {f : N.Domain → M.Domain} (cls : ClassMap jensenClass T f)
    {a b c d : N.Domain} (ha : f a = R) (hb : f b = θ) (hc : f c = q) (hd : f d = r) :
    Reads (M := M) R Γ θ q r y B T ↔
      Theta (kp_pair_l (ZF.modelsKP W)) a b ∧
      ∃ z, f z = y ∧ Ob_eval_d (kp_pair_l (ZF.modelsKP W)) c d z := by
  have law (z : N.Domain) (hz : f z = y) :
      Formula.satisfies ((((env (M := M) R Γ θ q r).push y).push B).push T) test ↔
        Theta (kp_pair_l (ZF.modelsKP W)) a b ∧
        Ob_eval_d (kp_pair_l (ZF.modelsKP W)) c d z := by
    let η : Env N 5 := ⟨fun i => [a,b,c,d,z].get i,fun _ => a⟩
    refine (cls.rel_sat goal goal_closed .newest args _ η rfl
      (Fin.cases ha.symm (Fin.cases hb.symm (Fin.cases hc.symm (Fin.cases hd.symm
        (Fin.cases hz.symm (fun i => i.elim0))))))).trans ?_
    exact and_congr (theta_sat_l _ W.1 η (.bound 0) (.bound 1))
      (ob_eval_sat_l _ W.1 η (.bound 2) (.bound 3) (.bound 4))
  constructor
  · rintro ⟨mem,h⟩
    obtain ⟨z,hz⟩ := (cls.range y).mp mem
    obtain ⟨t,v⟩ := (law z hz).mp h
    exact ⟨t,z,hz,v⟩
  · rintro ⟨t,z,hz,v⟩
    exact ⟨(cls.range y).mpr ⟨z,hz⟩,(law z hz).mpr ⟨t,v⟩⟩

variable (W : N.Models ZF) {e : N.Domain → M.Domain} (j : Im_d e)
    {a g θ q r y B T p : N.Domain}
include j W

theorem getTheta (s : Seed (M := N) B a T)
    (oθ : M.IsOrdinal (e θ)) (oq : M.IsOrdinal (e q)) (hr : N.mem r a)
    (raw : Reads (M := N) a g θ q r y B T) :
    ThetaAt Z (s.image Z W j) (e θ) := by
  have t := s.image Z W j
  have k := la_inner_l Z t.transitive
  obtain ⟨b,hb⟩ := k.ord _ oθ
  obtain ⟨c,hc⟩ := k.ord _ oq
  obtain ⟨d,_,hd⟩ := (k.full (t.real Z) (e r)).mp ((j.full a _).mpr ⟨r,hr,rfl⟩)
  obtain ⟨f,cls,comm⟩ := nested_jensen Z W j t.transitive T (fun _ => Iff.rfl)
  exact ⟨b,hb,((reads_iff (la_model_zf_l _ Z t.transitive) cls (j.inj (comm (t.real Z)))
    (j.inj ((comm b).trans hb)) (j.inj ((comm c).trans hc))
    (j.inj ((comm d).trans hd))).mp raw).1⟩

/-- Transfer OD from one real in a local model through a Θ index. The
parameter B naming the local model disappears from the conclusion. -/
theorem transfer (oa : Ob_d (M := N) p a) (og : Ob_d (M := N) p g)
    (hr : N.mem r a) (or' : Ob_d (M := N) p r)
    (sep : ThetaSeparates Z (e a) (e g))
    {D U : M.Domain} (hD : M.mem D (e g)) (s : Seed (M := M) D (e a) U)
    {d z : (relativeModel Z U).Domain} (hd : d.val = e r) (hz : z.val = e y)
    (od : Ob_d (M := relativeModel Z U) d z) : Ob_d (M := N) p y := by
  let K := la_model_zf_l U Z s.transitive
  let J := kp_pair_l (ZF.modelsKP K)
  have k := la_inner_l Z s.transitive
  obtain ⟨c,hc⟩ := (ob_code_l J K).mp od
  obtain ⟨b,hb⟩ := theta_exists K (s.real Z)
  have ord := @KP.kp_ord_image_l _ _ (ZF.modelsKP K) (ZF.modelsKP Z) Subtype.val k.inj k.full
  have co := ord.mp (hc.elim fun _ t => od_eval_ordinal_l J K t.1)
  have bo := ord.mp hb.1
  obtain ⟨q,hq⟩ := j.ord _ co
  obtain ⟨θ,hθ⟩ := j.ord _ bo
  have back := @KP.kp_ord_image_l _ _ (ZF.modelsKP W) (ZF.modelsKP Z) e j.inj j.full
  have oq : M.IsOrdinal (e q) := hq.symm ▸ co
  have ot : M.IsOrdinal (e θ) := hθ.symm ▸ bo
  let ρ := env (M := N) a g θ q r
  have par : ∀ i, Ob_d (M := N) p (ρ.bound i) :=
    Fin.cases oa (Fin.cases og (Fin.cases (ob_ordinal_l W p (back.mpr ot))
      (Fin.cases (ob_ordinal_l W p (back.mpr oq)) (Fin.cases or' (fun i => i.elim0)))))
  apply ob_closed_l W p formula ρ par
  intro x
  refine (read W a g θ q r x).trans ?_
  constructor
  · rintro ⟨A,V,⟨ha,t⟩,raw⟩
    have eq := sep hD ((j.full g (e A)).mpr ⟨A,ha,rfl⟩) s (t.image Z W j)
      ⟨b,hθ.symm,hb⟩ (getTheta Z W j t ot oq hr raw)
    obtain ⟨f,cls,comm⟩ := nested_jensen Z W j s.transitive V eq
    obtain ⟨_,z',hx,hz'⟩ := (reads_iff K cls (j.inj (comm (s.real Z)))
      (j.inj ((comm b).trans hθ.symm)) (j.inj ((comm c).trans hq.symm))
      (j.inj ((comm d).trans hd))).mp raw
    obtain rfl := ob_eval_unique_l J K hz' hc
    exact j.inj ((congrArg e hx.symm).trans ((comm _).trans hz))
  · rintro rfl
    obtain ⟨A,ha,hA⟩ := (j.full g _).mp hD
    obtain ⟨V,t⟩ := seed_exists W A a
    have t' := t.image Z W j
    rw [hA] at t'
    have eq := s.unique Z t'
    obtain ⟨f,cls,comm⟩ := nested_jensen Z W j s.transitive V (fun _ => by rw [eq])
    exact ⟨A,V,⟨ha,t⟩,(reads_iff K cls (j.inj (comm (s.real Z)))
      (j.inj ((comm b).trans hθ.symm)) (j.inj ((comm c).trans hq.symm))
      (j.inj ((comm d).trans hd))).mpr ⟨hb,z,j.inj ((comm z).trans hz),hc⟩⟩

end Local

/-- Local ordinal definability with one real parameter. The defining
model, ordinal code, and real are allowed to vary with the set. -/
def LocalOD (R Γ B : M.Domain) : Prop :=
  ∃ D U, M.mem D Γ ∧ ∃ s : Seed (M := M) D R U,
    ∃ d z : (relativeModel Z U).Domain, (relativeModel Z U).mem d (s.real Z) ∧
      z.val = B ∧ Ob_d (M := relativeModel Z U) d z

/-- A sufficient cofinality condition. Only a cofinal subfamily of
generators needs local definitions. This is a separate input from
Theorem 2.7(1), which quantifies over reals. -/
def Cofinal (R Γ : M.Domain) : Prop :=
  ∀ A, M.mem A Γ → ∃ B T, M.mem B Γ ∧ LocalOD Z R Γ B ∧
    Seed (M := M) B R T ∧ La_d T A

section Closure
variable (W : N.Models ZF) {e : N.Domain → M.Domain} (j : Im_d e)
  {a b p : N.Domain} {T : M.Domain}

include Z W j in
theorem closure (ha : Hb_d (M := N) p a) (hb : Hb_d (M := N) p b)
    (s : Seed (M := M) (e b) (e a) T) {x : N.Domain} (hx : La_d T (e x)) :
    Ob_d (M := N) p x := by
  let H := hb_model_l W p
  let V := hb_model_zf_l W p
  have i : Im_d (M := N) (N := H) Subtype.val :=
    ⟨fun _ _ eq => Subtype.ext eq,fun u y =>
      ⟨fun h => ⟨⟨y,ha_trans_l u.property h⟩,h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩,
      fun α h => ⟨⟨α,ha_ordinal_l W false p h⟩,rfl⟩⟩
  have k := j.comp_l i (ZF.modelsKP W) (ZF.modelsKP Z)
  obtain ⟨t,ht⟩ := seed_exists V (⟨b,hb⟩ : H.Domain) (⟨a,ha⟩ : H.Domain)
  have eq := s.unique Z (ht.image Z V k)
  obtain ⟨f,_,comm⟩ := nested_jensen Z V k s.transitive t (fun _ => by rw [eq])
  let y : (relativeModel Z T).Domain := ⟨e x,hx⟩
  have h : (f y).val = x := j.inj (comm y)
  exact h ▸ oa_bracket_l.mp (ha_oa_l (f y).property)
end Closure

section Choice
variable (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S)
local_alias "L" => relativeModel Z S
local_alias "W" => la_model_zf_l S Z s.transitive
local_alias "g" => gamma Z s
local_alias "a" => s.real Z

include real good s
/-- Once all reals are definable from the fixed parameter, so is
every locally definable generator and every set in the models they generate. -/
theorem choice_of_local (sep : ThetaSeparates Z R Γ)
    (cof : ∀ A, M.mem A Γ → ∃ B T, M.MemberSubset B R ∧ LocalOD Z R Γ B ∧
      Seed (M := M) B R T ∧ La_d T A)
    {p : L.Domain} (hp : Ob_d (M := L) p g)
    (reals : ∀ x, L.mem x a → Ob_d (M := L) p x) :
    L.SatisfiesSentence Axioms.choice := by
  have j := la_inner_l Z s.transitive
  obtain ⟨v,inside⟩ := Wadge.reflect_reals Z W j (r := a) real
  have oa := baire_ob W inside p
  have ha : Hb_d (M := L) p a := by
    apply ha_of_members_l W (oa_bracket_l.mpr oa)
    intro x hx
    apply ha_of_members_l W (oa_bracket_l.mpr (reals x hx))
    intro t ht
    obtain ⟨i,hi,k,hk,pair⟩ := (fn0_of_function_l (ZF.modelsKP W) ((inside.2 x).mp hx)).1 t ht
    have ov := inside.1.isOrdinal (ZF.modelsKP W)
    exact ha_kpair_l W (ha_ordinal_l W false p (ov.mem hi))
      (ha_ordinal_l W false p (ov.mem hk)) pair
  apply choice_of_gamma Z real good s hp
  intro x hx
  obtain ⟨B,T,hB,⟨D,U,hD,t,d,z,hd,hz,od⟩,seed,mem⟩ := cof x.val hx
  have Dmem := la_transitive_l S (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) hD
  let b : L.Domain := ⟨B,hz ▸ Wadge.subsets Z t s Dmem z.val z.property⟩
  obtain ⟨r,hr,er⟩ := (j.full a d.val).mp hd
  have ob : Ob_d (M := L) p b := Local.transfer Z W j oa hp hr (reals r hr)
    sep hD t er.symm hz od
  have hb : Hb_d (M := L) p b :=
    ha_of_members_l W (oa_bracket_l.mpr ob) (fun y hy => ha_trans_l ha (hB y.val hy))
  exact closure Z W j ha hb seed mem

theorem choice_of_cofinal (sep : ThetaSeparates Z R Γ) (cof : Cofinal Z R Γ)
    {p : L.Domain} (hp : Ob_d (M := L) p g)
    (reals : ∀ x, L.mem x a → Ob_d (M := L) p x) :
    L.SatisfiesSentence Axioms.choice := by
  apply choice_of_local Z real good s sep _ hp reals
  intro A hA
  obtain ⟨B,T,hB,h⟩ := cof A hA
  exact ⟨B,T,((good B).mp hB).1,h⟩

theorem choice_of_capture (sep : ThetaSeparates Z R Γ) (cof : Cofinal Z R Γ)
    (cap : ∀ x, M.mem x R → RealCapture Z R Γ x) :
    L.SatisfiesSentence Axioms.choice := by
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP W)).total a g
  apply choice_of_cofinal Z real good s sep cof
    (ob_pair_components_l W p (ob_parameter_l W p) hp).2
  intro x hx
  exact RelativeCode.ob_of_capture Z W (la_inner_l Z s.transitive) hp hx sep (cap x.val hx)
end Choice


section Cofinality

open LargeCardinal Category
/-- Woodin 2019, Theorem 2.4(1), restricted to the coded models of the project. -/
def UBClosure : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), (∃ e : Nat → V.Domain, Function.Surjective e) →
    Wd_proper_d (pairs C) → ∀ {w R Γ A S : V.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := V) w R Γ → V.mem A Γ → Seed (M := V) A R S →
      ∀ B, V.MemberSubset B R → La_d S B → V.mem B Γ

/-- Determinacy is needed only for payoffs in one relative model. -/
theorem ad_of_closure (closed : UBClosure) : WoodinAD := by
  intro V C cnt pc w R A S real sub ub s
  let Z := ZFC.models_zf_l C
  obtain ⟨Γ,good⟩ := topGamma_exists Z w R
  have hA := (good A).mpr ⟨sub,ub⟩
  have j := la_inner_l Z s.transitive
  apply Wadge.inner_ad (la_model_zf_l S Z s.transitive) j C cnt pc (r := s.real Z) real
  intro B hB
  exact ((good B.val).mp (closed V C cnt pc real good hA s B.val
    ((image_subset_iff_l _ j.inj j.full).mpr hB) B.property)).2

/-- Given a single generator A, some real cannot be captured by *any*
parameter in the internal power set of the reals of L(A,ℝ). The latter
family is a set in this model even when the ambient Γ is absent. -/
theorem missing_below (C : M.Models ZFC) (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ) (sep : ThetaSeparates (ZFC.models_zf_l C) R Γ)
    {A : M.Domain} (s : Seed (M := M) A R S)
    (closed : ∀ B, M.MemberSubset B R → La_d S B → M.mem B Γ) :
    ∃ x, M.mem x R ∧ ∀ B T, M.mem B Γ → ∀ t : Seed (M := M) B R T,
      (∃ z : (relativeHOD (ZFC.models_zf_l C) t.transitive).Domain, z.val.val = x) → ¬La_d S B := by
  let Z := ZFC.models_zf_l C
  let L := relativeModel Z S
  let W := la_model_zf_l S Z s.transitive
  have j := la_inner_l Z s.transitive
  let r := s.real Z
  obtain ⟨g,pow⟩ := ZF.exists_powerSet W r
  have sub : M.MemberSubset g.val Γ := by
    intro B hB
    obtain ⟨b,hb,rfl⟩ := (j.full g B).mp hB
    exact closed b.val ((image_subset_iff_l _ j.inj j.full).mpr ((pow b).mp hb)) b.property
  have cmp : ThetaSeparates Z R g.val :=
    fun h₁ h₂ => sep (sub _ h₁) (sub _ h₂)
  obtain ⟨p,hp⟩ := (kp_pair_l (ZF.modelsKP W)).total r g
  have miss : ∃ x, L.mem x r ∧ ¬Ob_d (M := L) p x := by
    apply Classical.byContradiction
    intro no
    have all x (hx : L.mem x r) : Ob_d (M := L) p x :=
      Classical.byContradiction fun bad => no ⟨x,hx,bad⟩
    obtain ⟨v,hv⟩ := ZF.exists_omega W
    have om := image_omega_kp_l Subtype.val j.inj j.full W (ZF.modelsKP Z) hv
    obtain rfl := real.1.eq_l Z.1 om
    obtain ⟨d,_,hd⟩ := hv.1.1
    obtain ⟨D,sd,color⟩ := color_of_all_ob W hv d all
    have bad := (color_image j W Z color).not_ub C real (d := d.val) hd
    exact bad ((good D.val).mp (sub _ ((pow D).mpr sd))).2
  obtain ⟨x,hx,nx⟩ := miss
  refine ⟨x.val,hx,?_⟩
  intro B T hB t cap mem
  let b : L.Domain := ⟨B,mem⟩
  have bg : L.mem b g := (pow b).mpr (fun y hy => ((good B).mp hB).1 y.val hy)
  exact nx (RelativeCode.ob_of_capture Z W j hp hx cmp ⟨B,T,bg,t,cap⟩)

/-- Only the capturing parameter for a real needs a local definition.
No cofinality of the resulting family is included in this predicate. -/
def BasedCapture (R Γ x : M.Domain) : Prop :=
  ∃ B T, M.mem B Γ ∧ LocalOD Z R Γ B ∧ ∃ t : Seed (M := M) B R T,
    ∃ z : (relativeHOD Z t.transitive).Domain, z.val.val = x

theorem cofinal_of_based (C : M.Models ZFC) (real : Baire_d (pairs C) w R)
    (good : TopGamma (M := M) w R Γ)
    {F : M.Domain} (finite : Fseq_space_d (pairs C) w w F)
    (alts : Wadge.Alternatives (M := M) R Γ F)
    (closed : ∀ A S, M.mem A Γ → Seed (M := M) A R S →
      ∀ B, M.MemberSubset B R → La_d S B → M.mem B Γ)
    (based : ∀ x, M.mem x R → BasedCapture (ZFC.models_zf_l C) R Γ x) :
    Cofinal (ZFC.models_zf_l C) R Γ := by
  let Z := ZFC.models_zf_l C
  intro A hA
  obtain ⟨S,s⟩ := seed_exists Z A R
  have sep : ThetaSeparates Z R Γ := Wadge.theta_separates Z real good finite alts
  obtain ⟨x,hx,miss⟩ := missing_below C real good sep s (closed A S hA s)
  obtain ⟨B,T,hB,od,t,z,hz⟩ := based x hx
  obtain ⟨_,_,cover⟩ := Wadge.cover_of_alternative Z s t real finite ((good B).mp hB).1
    (alts hA hB s) (miss B T hB t ⟨z,hz⟩)
  exact ⟨B,T,hB,od,t,cover.param_mem Z s t ((good A).mp hA).1⟩
end Cofinality

/-- The outstanding cofinality assertion for the original countable models. -/
def LocalCofinality : Prop :=
  ∀ (A : Structure.{0}) (C : A.Models ZFC), (∃ e : Nat → A.Domain, Function.Surjective e) →
    Ultimate (ZFC.models_zf_l C) → ∀ {w R Γ : A.Domain}, Baire_d (pairs C) w R →
      TopGamma (M := A) w R Γ → Cofinal (ZFC.models_zf_l C) R Γ

/-- Conditional proof of the full choice clause, with the original seed order. -/
theorem woodinChoice (cap : WoodinPointwise) (cmp : WoodinTheta)
    (cof : LocalCofinality) : WoodinChoice := by
  intro A C cnt u w R Γ real good
  let Z := ZFC.models_zf_l C
  obtain ⟨S,s⟩ := seed_exists Z Γ R
  exact ⟨S,flip s,choice_of_capture Z real good s (cmp A C cnt u.woodins real good)
    (cof A C cnt u real good) (cap A C cnt u real good)⟩

/-- A purely local question inside a single ZF model. Can a HOD real be
captured using a generator definable there from a real and ordinals?
There is no predicate for universal Baireness in this question. -/
def RealBasis (R : M.Domain) : Prop :=
  ∀ x, M.mem x R → Hod_d (M := M) x →
    ∃ b t, M.MemberSubset b R ∧ (∃ d, M.mem d R ∧ Ob_d (M := M) d b) ∧
      ∃ s : Seed (M := M) b R t, ∃ y : (relativeHOD Z s.transitive).Domain,
        y.val.val = x

/-- The two Jensen presentations evaluate the *same* HOD formula at
the same point, even when neither has externally well-founded ordinals. -/
theorem nested_hod (W : N.Models ZF) {e : N.Domain → M.Domain} (j : Im_d e)
    {a b t : N.Domain} (s : Seed (M := N) b a t)
    (y : (relativeHOD W s.transitive).Domain) :
    ∃ z : (relativeHOD Z (s.image Z W j).transitive).Domain,
      z.val.val = e y.val.val := by
  have u := s.image Z W j
  obtain ⟨f,cls,comm⟩ := nested_jensen Z W j u.transitive t (fun _ => Iff.rfl)
  obtain ⟨z,hz⟩ := (cls.range y.val.val).mp
    (((jensen_class W s.transitive).range y.val.val).mpr ⟨y.val,rfl⟩)
  let ρ : Env N 2 := ⟨fun i => [t,y.val.val].get i,fun _ => t⟩
  let η : Env (relativeModel W t) 1 := ⟨fun _ => y.val,fun _ => y.val⟩
  let ξ : Env (relativeModel Z (e t)) 1 := ⟨fun _ => z,fun _ => z⟩
  have h := (jensen_class W s.transitive).rel_sat (hod_m (.newest : Term 1))
    (hod_m_freeClosed _ rfl) .newest (fun _ => .bound 1) ρ η rfl (fun _ => rfl)
  have k := cls.rel_sat (hod_m (.newest : Term 1)) (hod_m_freeClosed _ rfl)
    .newest (fun _ => .bound 1) ρ ξ rfl (fun _ => hz.symm)
  have hz' := (hod_sat_l ξ .newest).mp
    (k.mp (h.mpr ((hod_sat_l η .newest).mpr y.property)))
  exact ⟨⟨z,hz'⟩,(comm z).symm.trans (congrArg e hz)⟩

theorem based_of_basis {x : M.Domain} (hx : M.mem x R)
    (cap : RealCapture Z R Γ x)
    (closed : ∀ A S, M.mem A Γ → Seed (M := M) A R S →
      ∀ B, M.MemberSubset B R → La_d S B → M.mem B Γ)
    (basis : ∀ D U, M.mem D Γ → ∀ t : Seed (M := M) D R U,
      RealBasis (la_model_zf_l U Z t.transitive) (t.real Z)) :
    BasedCapture Z R Γ x := by
  obtain ⟨D,U,hD,t,z,rfl⟩ := cap
  let W := la_model_zf_l U Z t.transitive
  have j := la_inner_l Z t.transitive
  obtain ⟨b,v,sub,⟨d,hd,ob⟩,s,y,eq⟩ := basis D U hD t z.val hx z.property
  have hb := closed D U hD t b.val ((image_subset_iff_l _ j.inj j.full).mpr sub) b.property
  obtain ⟨z',hz⟩ := nested_hod Z W j s y
  exact ⟨b.val,v.val,hb,⟨D,U,hD,t,d,b,hd,rfl,ob⟩,s.image Z W j,z',
    hz.trans (congrArg Subtype.val eq)⟩

/-- Scope of the remaining local basis problem. This hypothesis concerns
HOD reals of one AD model, with no Ultimate-L or ambient choice conclusion. -/
def LocalRealBasis : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), (∃ e : Nat → V.Domain, Function.Surjective e) →
    LargeCardinal.Wd_proper_d (pairs C) → ∀ {w R D U : V.Domain},
      Baire_d (pairs C) w R → V.MemberSubset D R →
      UniversalBaire (M := V) w R D → ∀ t : Seed (M := V) D R U,
        let Z := ZFC.models_zf_l C
        RealBasis (la_model_zf_l U Z t.transitive) (t.real Z)

/-- No cofinality or comparison postulate is needed in this route. -/
theorem cofinality_of_basis (closed : UBClosure) (cap : WoodinPointwise)
    (basis : LocalRealBasis) : LocalCofinality := by
  intro V C cnt u w R Γ real good
  let Z := ZFC.models_zf_l C
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l (pairs C) Z real.1 w
  have cl (A S) (h : V.mem A Γ) (s : Seed (M := V) A R S) :=
    closed V C cnt u.woodins real good h s
  apply cofinal_of_based C real good finite
    ((ad_of_closure closed).pair.wadge V C cnt u.woodins real good finite) cl
  intro x hx
  apply based_of_basis Z hx (cap V C cnt u real good x hx) cl
  intro D U hD t
  obtain ⟨sub,ub⟩ := (good D).mp hD
  exact basis V C cnt u.woodins real sub ub t

theorem choice_of_basis (closed : UBClosure) (cap : WoodinPointwise)
    (basis : LocalRealBasis) : WoodinChoice :=
  woodinChoice cap (ad_of_closure closed).theta (cofinality_of_basis closed cap basis)


namespace Bounded

/-- A fixed bounded matrix with arguments ω, ℝ, a real, and a set of
reals. All quantifiers over sets of reals are kept outside the matrix. -/
structure Test where
  matrix : Formula 1 4
  bounded : matrix.IsDelta0
  closed : matrix.FreeClosed

def Holds (φ : Test) (w R x B : M.Domain) : Prop :=
  Formula.satisfies (⟨fun i => [w,R,x,B].get i,fun _ => w⟩ : Env M 4) φ.matrix

theorem absolute {e : N.Domain → M.Domain} (j : Im_d e) (φ : Test)
    (w R x B : N.Domain) :
    Holds (M := N) φ w R x B ↔ Holds (M := M) φ (e w) (e R) (e x) (e B) := by
  let ρ : Env N 4 := ⟨fun i => [w,R,x,B].get i,fun _ => w⟩
  let η : Env M 4 := ⟨fun i => [e w,e R,e x,e B].get i,fun _ => e w⟩
  have eq : image_env_l e ρ = η := by
    unfold η
    rw [image_env_l]
    exact Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))),rfl⟩
  have h := delta0_image_l e j.inj j.full φ.bounded ρ
  rw [eq] at h
  exact h

/-- Only real arguments are tested. The quantifier over B ranges over the
sets available in the model evaluating the formula. -/
def Defines (φ : Test) (w R : M.Domain) : Prop :=
  ∀ x, M.mem x R → (Od_d (M := M) x ↔
    ∃ B, M.MemberSubset B R ∧ Holds (M := M) φ w R x B)

/-- Witness selection for the one matrix in use. No function choosing
witnesses simultaneously is required. -/
def Basis (φ : Test) (w R : M.Domain) : Prop :=
  ∀ x, M.mem x R → (∃ B, M.MemberSubset B R ∧ Holds (M := M) φ w R x B) →
    ∃ B, M.MemberSubset B R ∧ Holds (M := M) φ w R x B ∧ Ob_d (M := M) x B

/-- If a bounded witness survives in a smaller same-real model, membership
in the pointclass defined by that witness survives there too. -/
theorem descend {φ : Test} (real : Baire_d I w R) {x B T : M.Domain}
    (hx : M.mem x R) (sub : M.MemberSubset B R) (h : Holds (M := M) φ w R x B)
    (t : Seed (M := M) B R T)
    (defines : ∀ v, Baire_d (kp_pair_l (ZF.modelsKP (la_model_zf_l T Z t.transitive)))
      v (t.real Z) → Defines (M := relativeModel Z T) φ v (t.real Z)) :
    ∃ y : (relativeHOD Z t.transitive).Domain, y.val.val = x := by
  let K := relativeModel Z T
  let W := la_model_zf_l T Z t.transitive
  let b : K.Domain := ⟨B,t.contains_left Z⟩
  have j := la_inner_l Z t.transitive
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r := t.real Z) real
  have eq := real.1.eq_l Z.1 (image_omega_kp_l Subtype.val j.inj j.full W (ZF.modelsKP Z) hv.1)
  obtain ⟨y,hy,ey⟩ := (j.full (t.real Z) x).mp hx
  have inside : Holds (M := K) φ v (t.real Z) y b := by
    apply (absolute j φ v (t.real Z) y b).mpr
    rw [← eq,ey]
    exact h
  have od := (defines v hv y hy).mpr ⟨b,fun z hz => sub z.val hz,inside⟩
  have fn := fn0_of_function_l (ZF.modelsKP W) ((hv.2 y).mp hy)
  exact ⟨⟨y,(hod_iff_od_real W hv.1 fn).mpr od⟩,ey⟩

/-- This is a sufficient condition on the local pointclass, rather than
a claim that a single formula has already been constructed. -/
def LocalTests : Prop :=
  ∀ (V : Structure.{0}) (C : V.Models ZFC), (∃ e : Nat → V.Domain, Function.Surjective e) →
    LargeCardinal.Wd_proper_d (pairs C) → ∀ {w R : V.Domain},
      Baire_d (pairs C) w R → ∃ φ : Test, ∀ {D U : V.Domain}, V.MemberSubset D R →
        UniversalBaire (M := V) w R D → ∀ t : Seed (M := V) D R U,
          let Z := ZFC.models_zf_l C
          let L := relativeModel Z U
          let W := la_model_zf_l U Z t.transitive
          ∀ v, Baire_d (kp_pair_l (ZF.modelsKP W)) v (t.real Z) →
            Defines (M := L) φ v (t.real Z) ∧ Basis (M := L) φ v (t.real Z)

theorem based_of_tests (closed : UBClosure) (tests : LocalTests) (V : Structure.{0})
    (C : V.Models ZFC) (cnt : ∃ e : Nat → V.Domain, Function.Surjective e)
    (pc : LargeCardinal.Wd_proper_d (pairs C)) {w R Γ x : V.Domain}
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := V) w R Γ)
    (hx : V.mem x R) (cap : RealCapture (ZFC.models_zf_l C) R Γ x) :
    BasedCapture (ZFC.models_zf_l C) R Γ x := by
  let Z := ZFC.models_zf_l C
  obtain ⟨φ,valid⟩ := tests V C cnt pc real
  obtain ⟨D,U,hD,t,z,rfl⟩ := cap
  let W := la_model_zf_l U Z t.transitive
  have j := la_inner_l Z t.transitive
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r := t.real Z) real
  obtain ⟨sd,ub⟩ := (good D).mp hD
  obtain ⟨defn,pick⟩ := valid sd ub t v hv
  obtain ⟨b,sb,hb,ob⟩ := pick z.val hx ((defn z.val hx).mp (hod_od_l z.property))
  have sub := (image_subset_iff_l _ j.inj j.full).mpr sb
  have bg := closed V C cnt pc real good hD t b.val sub b.property
  have eq := real.1.eq_l Z.1 (image_omega_kp_l Subtype.val j.inj j.full W (ZF.modelsKP Z) hv.1)
  have up := (absolute j φ v (t.real Z) z.val b).mp hb
  rw [← eq] at up
  obtain ⟨T,s⟩ := seed_exists Z b.val R
  exact ⟨b.val,T,bg,⟨D,U,hD,t,z.val,b,hx,rfl,ob⟩,s,
    descend Z real hx sub up s (fun i hi => (valid sub ((good _).mp bg).2 s i hi).1)⟩

theorem choice (closed : UBClosure) (cap : WoodinPointwise) (tests : LocalTests) :
    WoodinChoice := by
  apply woodinChoice cap (ad_of_closure closed).theta
  intro V C cnt u w R Γ real good
  let Z := ZFC.models_zf_l C
  obtain ⟨F,finite⟩ := ZF.fseq_space_exists_l (pairs C) Z real.1 w
  apply cofinal_of_based C real good finite
    ((ad_of_closure closed).pair.wadge V C cnt u.woodins real good finite)
    (fun _ _ h s => closed V C cnt u.woodins real good h s)
  exact fun x hx => based_of_tests closed tests V C cnt u.woodins real good hx
    (cap V C cnt u real good x hx)

end Bounded

/-- The strict inclusion in Remark 4.4, with an actual witness in the
specified Jensen model. Only the pointwise clause of 2.7 is needed here. -/
theorem strict (C : M.Models ZFC) (u : Ultimate (ZFC.models_zf_l C))
    (real : Baire_d (pairs C) w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S) (pw : M.SatisfiesSentence pointwiseSentence) :
    (∀ A, M.mem A Γ → M.MemberSubset A R ∧ La_d S A) ∧
      ∃ A, M.MemberSubset A R ∧ La_d S A ∧ ¬ M.mem A Γ ∧
        ¬ UniversalBaire (M := M) w R A := by
  let Z := ZFC.models_zf_l C
  refine ⟨fun A h => ⟨((good A).mp h).1,
    la_transitive_l S (ZF.models_kpi_l Z) s.transitive (s.contains_left Z) h⟩,?_⟩
  apply Classical.byContradiction
  intro no
  have tr : Trace (M := M) R Γ := by
    apply (trace_iff_queries Z real good s).mpr
    refine (all_iff Z real good s (UniversalBaire (M := M) w R)).mpr ?_
    intro A sub la
    exact Classical.byContradiction fun bad =>
      no ⟨A,sub,la,fun h => bad ((good _).mp h).2,bad⟩
  obtain ⟨x,hx,miss⟩ := uncaptured_of_trace C u.woodins real good tr
  exact miss ((sat_pointwise Z real good).mp pw x hx)

/-- Object-language form, independent of any §3.7 or supercompact input. -/
theorem separation_derivation (thm27 : Derives ultimateZFC pointwiseSentence) :
    Derives ultimateZFC (negative traceSentence) := by
  apply FirstOrderSemantics.complete_l (complete_ext (.inl (.zf .extensionality)))
  intro V h
  obtain ⟨C,u⟩ := models_ultimateZFC.mp h
  apply satisfies_negative.mpr
  intro tr
  obtain ⟨w,R,Γ,real,good,t⟩ := (satisfies_trace (ZFC.models_zf_l C)).mp tr
  obtain ⟨x,hx,miss⟩ := uncaptured_of_trace C u.woodins real good t
  exact miss ((sat_pointwise _ real good).mp (FirstOrderSemantics.sound_l h thm27) x hx)

open Lean in
run_cmd do
  for n in [``choice_iff_one_parameter, ``choice_of_basis, ``Bounded.choice,
      ``woodinChoice, ``strict, ``separation_derivation] do
    if (← Lean.collectAxioms n).contains ``sorryAx then
      throwError "Incomplete proof of {n}"

#print axioms choice_iff_one_parameter
#print axioms woodinChoice
#print axioms choice_of_basis
#print axioms Bounded.choice
#print axioms strict
#print axioms separation_derivation

end UltimateL.Intro.Remark44
