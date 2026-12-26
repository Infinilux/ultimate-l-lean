import UltimateL_WoodinGHSteelRelativeFormula
import UltimateL_WoodinDerivedHCTwoFormula

/-! The two real predicate symbols in Steel §6.4 are interpreted by
separate native presentations in the same small generic extension.
Only the actual real domain, not a new ordinal or predicate code, is
shared by the two readings. -/
namespace UltimateL.Intro.WeakCollapse.ReflectingMeasures
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary Pmax Relative
open UltimateL.Sealing UltimateL.Sealing.Measure
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
variable {w L P U : M.Domain} (c : SteelQueryContext C w L P U)
variable {G : M.Domain → Prop} (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l c.order Z g
local_alias "J" => kp_pair_l (ZF.modelsKP ZE)
variable (e : FullMap M E)
  (ground : ∀ z, Gval_d M P U P G z (e.map z))

inductive SteelBiFormula : Nat → Type where
  | mono {n} : Bool → Rt_form_m n → SteelBiFormula n
  | neg {n} : SteelBiFormula n → SteelBiFormula n
  | conj {n} : SteelBiFormula n → SteelBiFormula n → SteelBiFormula n
  | existsR {n} : SteelBiFormula (n+1) → SteelBiFormula n

noncomputable def SteelBiFormula.read (a : Bool → M.Domain) (R : M.Domain) :
    {n : Nat} → SteelBiFormula n → (Fin n → M.Domain) → Prop
  | _, .mono i ψ, v => Rt_truth_d (a i) R ψ v
  | _, .neg ψ, v => ¬ ψ.read a R v
  | _, .conj ψ χ, v => ψ.read a R v ∧ χ.read a R v
  | _, .existsR ψ, v => ∃ b, M.mem b R ∧ ψ.read a R (Fin.cases b v)

include c g e ground in
theorem steel_bi_query {A : Bool → M.Domain} {B : Bool → E.Domain}
    {R : M.Domain} {S : E.Domain} (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (oracle : ∀ i : Bool, SteelQuery C c g e (fun x => M.mem x (A i)) (fun x => E.mem x (B i)))
    {n} (φ : SteelBiFormula n) :
    SteelQuery C c g e (SteelReadRaw Z w c.Dig (φ.read A R))
      (SteelReadRaw ZE (e.map w) (e.map c.Dig) (φ.read B S)) := by
  have di := kq_digits_image_l Z ZE e.map e.inj e.full c.digits
  have dom x : M.mem x R ↔ Fn0_d w w x :=
    (real.2 x).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have dom' x : E.mem x S ↔ Fn0_d (e.map w) (e.map w) x :=
    (real'.2 x).trans ⟨fn0_of_function_l (ZF.modelsKP ZE),fn0_function_l (ZF.modelsKP ZE)⟩
  induction φ with
  | mono i ψ => exact steel_query_real_formula C c g e ground real real' (oracle i) ψ
  | neg ψ ih =>
    exact SteelQuery.congr C c g e (steel_query_not C c g e ground ih)
      (fun _ fr => steel_read_raw_not Z c.digits fr _) (fun _ fr => steel_read_raw_not ZE di fr _)
  | conj ψ χ ih jh =>
    exact SteelQuery.congr C c g e (steel_query_and C c g e ground ih jh)
      (fun _ fr => steel_read_raw_and Z c.digits fr _ _) (fun _ fr => steel_read_raw_and ZE di fr _ _)
  | existsR ψ ih =>
    exact SteelQuery.congr C c g e (steel_query_exists C c g e ih)
      (fun _ fr => (steel_read_raw_exists Z c.digits fr _).trans (exists_congr fun _ =>
        and_congr_right fun _ => exists_congr fun y => and_congr (dom y).symm Iff.rfl))
      (fun _ fr => (steel_read_raw_exists ZE di fr _).trans (exists_congr fun _ =>
        and_congr_right fun _ => exists_congr fun y => and_congr (dom' y).symm Iff.rfl))

noncomputable def steel_hc_bi_compile : {n m : Nat} →
    HcTwoFormula n → Fin m → Fin m → (Fin n → Fin m) → SteelBiFormula m
  | _, _, .falsum, _, _, _ => .mono false .falsum
  | _, _, .equal i j, f, g, v => .mono false (kc_rt_rename_m kc_eq_t (fun k => [f,g,v i,v j].get k))
  | _, _, .member i j, f, g, v => .mono false (kc_rt_rename_m kc_mem_t (fun k => [f,g,v i,v j].get k))
  | _, _, .holds flag i, f, g, v => .mono flag (kc_rt_rename_m kc_pred_t (fun k => [f,g,v i].get k))
  | _, _, .neg φ, f, g, v => .neg (steel_hc_bi_compile φ f g v)
  | _, _, .conj φ ψ, f, g, v => .conj (steel_hc_bi_compile φ f g v) (steel_hc_bi_compile ψ f g v)
  | _, _, .existsE φ, f, g, v => .existsR (.conj
    (.mono false (kc_rt_rename_m kc_valid_t (fun k => [f.succ,g.succ,0].get k)))
    (steel_hc_bi_compile φ f.succ g.succ (Fin.cases 0 (fun i => (v i).succ))))

set_option maxHeartbeats 2200000 in
theorem steel_hc_bi_compile_correct (Z₀ : M.Models ZF) {ω z R A B : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d (kp_pair_l (ZF.modelsKP Z₀)) ω)
    (hz : ∀ t, ¬ M.mem t z) (zw : M.mem z ω) (real : ∀ b, M.mem b R ↔ Fn0_d ω ω b)
    (subA : M.MemberSubset A R) (subB : M.MemberSubset B R)
    {n m} (φ : HcTwoFormula n) (p q : Fin m) (τ : Fin n → Fin m) (v : Fin m → M.Domain)
    (x : Fin n → M.Domain) (idx : Kc_index_d (kp_pair_l (ZF.modelsKP Z₀)) ω (v p) (v q))
    (names : ∀ i, Kh_name_d ω z (v p) (v q) (v (τ i)) (x i)) :
    (steel_hc_bi_compile φ p q τ).read (fun k => if k then B else A) R v ↔
      φ.truth (Kh_counted_d ω) A B x := by
  induction φ generalizing m with
  | falsum => rfl
  | equal i j =>
    obtain ⟨D,T,F,hi⟩ := names i
    obtain ⟨D',T',F',hj⟩ := names j
    have slots : v ∘ (fun k => [p,q,τ i,τ j].get k) = fun k => [v p,v q,v (τ i),v (τ j)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    change Rt_truth_d A R (kc_rt_rename_m kc_eq_t (fun k => [p,q,τ i,τ j].get k)) v ↔ x i = x j
    refine (kc_rt_rename_truth_l kc_eq_t _ A R v).trans ?_
    refine (Iff.of_eq (congrArg (Rt_truth_d A R kc_eq_t) slots)).trans ?_
    exact kc_eq_truth_l Z₀ hw idx hz zw (fun r => (real r).mpr) hi hj
  | member i j =>
    obtain ⟨D,T,F,hi⟩ := names i
    obtain ⟨D',T',F',hj⟩ := names j
    have slots : v ∘ (fun k => [p,q,τ i,τ j].get k) = fun k => [v p,v q,v (τ i),v (τ j)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0)))))
    change Rt_truth_d A R (kc_rt_rename_m kc_mem_t (fun k => [p,q,τ i,τ j].get k)) v ↔ M.mem (x i) (x j)
    refine (kc_rt_rename_truth_l kc_mem_t _ A R v).trans ?_
    refine (Iff.of_eq (congrArg (Rt_truth_d A R kc_mem_t) slots)).trans ?_
    exact kc_mem_truth_l Z₀ hw idx hz zw (fun r => (real r).mpr) hi hj
  | holds flag i =>
    obtain ⟨D,T,F,hi⟩ := names i
    have slots : v ∘ (fun k => [p,q,τ i].get k) = fun k => [v p,v q,v (τ i)].get k :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun k => k.elim0))))
    change Rt_truth_d (if flag then B else A) R
      (kc_rt_rename_m kc_pred_t (fun k => [p,q,τ i].get k)) v ↔ M.mem (x i) (if flag then B else A)
    have sub : M.MemberSubset (if flag then B else A) R := by cases flag <;> assumption
    refine (kc_rt_rename_truth_l kc_pred_t _ (if flag then B else A) R v).trans ?_
    refine (Iff.of_eq (congrArg (Rt_truth_d (if flag then B else A) R kc_pred_t) slots)).trans ?_
    exact kc_pred_truth_l Z₀ hw idx.fst hz zw real sub hi
  | neg _ ih => exact not_congr (ih p q τ v x idx names)
  | conj _ _ ih jh => exact and_congr (ih p q τ v x idx names) (jh p q τ v x idx names)
  | @existsE n ψ ih =>
    let σ : Fin (n+1) → Fin (m+1) := Fin.cases 0 (fun i => (τ i).succ)
    let a : Bool → M.Domain := fun k => if k then B else A
    have child b y (nm : Kh_name_d ω z (v p) (v q) b y) :
        (steel_hc_bi_compile ψ p.succ q.succ σ).read a R (Fin.cases b v) ↔
          ψ.truth (Kh_counted_d ω) A B (Fin.cases y x) := by
      let v' : Fin (m+1) → M.Domain := Fin.cases b v
      let y' : Fin (n+1) → M.Domain := Fin.cases y x
      have ns : ∀ i, Kh_name_d ω z (v' p.succ) (v' q.succ) (v' (σ i)) (y' i) :=
        Fin.cases nm names
      exact ih p.succ q.succ σ v' y' idx ns
    change (∃ b, M.mem b R ∧
      Rt_truth_d A R (kc_rt_rename_m kc_valid_t (fun k => [p.succ,q.succ,0].get k)) (Fin.cases b v) ∧
      (steel_hc_bi_compile ψ p.succ q.succ σ).read a R (Fin.cases b v)) ↔
      ∃ y, Kh_counted_d ω y ∧ ψ.truth (Kh_counted_d ω) A B (Fin.cases y x)
    constructor
    · rintro ⟨b,br,valid,truth⟩
      obtain ⟨y,yh,nm⟩ := kc_valid_name_l Z₀ hw dc hz zw real idx br ((kc_guard_truth_l v p q b).mp valid)
      exact ⟨y,yh,(child b y nm).mp truth⟩
    · rintro ⟨y,⟨T,F,cover⟩,truth⟩
      obtain ⟨b,D,g,fb,cert⟩ := kc_object_encode_l Z₀ hw zw idx cover
      have check := cert.valid_l Z₀ (A := A) hw hz zw real idx fb.1
      exact ⟨b,(real b).mpr fb.1,(kc_guard_truth_l v p q b).mpr check,(child b y ⟨D,T,g,cert⟩).mpr truth⟩

include c g e ground in
set_option maxHeartbeats 2500000 in
theorem steel_hc_two_formula_truth {A₀ A₁ R : M.Domain} {B₀ B₁ S : E.Domain}
    (real : Baire_d I w R) (real' : Baire_d J (e.map w) S)
    (s₀ : M.MemberSubset A₀ R) (s₁ : M.MemberSubset A₁ R)
    (s₀' : E.MemberSubset B₀ S) (s₁' : E.MemberSubset B₁ S)
    (q₀ : SteelQuery C c g e (fun x => M.mem x A₀) (fun x => E.mem x B₀))
    (q₁ : SteelQuery C c g e (fun x => M.mem x A₁) (fun x => E.mem x B₁))
    (dcE : Dc_d J (e.map w)) {n} (φ : HcTwoFormula n) (x : Fin n → M.Domain)
    (hc : ∀ j, Kh_counted_d w (x j)) :
    φ.truth (Kh_counted_d w) A₀ A₁ x ↔
      φ.truth (Kh_counted_d (e.map w)) B₀ B₁ (e.map ∘ x) := by
  classical
  let A : Bool → M.Domain := fun b => if b then A₁ else A₀
  let B : Bool → E.Domain := fun b => if b then B₁ else B₀
  have qs b : SteelQuery C c g e (fun x => M.mem x (A b)) (fun x => E.mem x (B b)) := by
    cases b
    · exact q₀
    · exact q₁
  have dc := ZFC.dc_l I C c.omega
  obtain ⟨z,hz,zw⟩ := c.omega.1.1
  obtain ⟨f,g₀,idx⟩ := kc_index_exists_l Z c.omega
  have names j : ∃ b, Fn0_d w w b ∧ Kh_name_d w z f g₀ b (x j) := by
    obtain ⟨D,L,Cov⟩ := hc j
    obtain ⟨b,P,F,fr,cert⟩ := kc_object_encode_l Z c.omega zw idx Cov
    exact ⟨b,fr.1,P,D,F,cert⟩
  let b j := Classical.choose (names j)
  let p : Fin (n+2) := 0
  let q : Fin (n+2) := 1
  let v : Fin (n+2) → M.Domain := Fin.cases f (Fin.cases g₀ b)
  let τ (i : Fin n) := i.succ.succ
  let ψ := steel_hc_bi_compile φ p q τ
  have vr : ∀ j, Fn0_d w w (v j) :=
    Fin.cases idx.fst (Fin.cases idx.snd (fun j => (Classical.choose_spec (names j)).1))
  have nr j : Kh_name_d w z (v p) (v q) (v (τ j)) (x j) := (Classical.choose_spec (names j)).2
  have ne j : Kh_name_d (e.map w) (e.map z) ((e.map ∘ v) p) ((e.map ∘ v) q)
      ((e.map ∘ v) (τ j)) ((e.map ∘ x) j) := by
    obtain ⟨D,T,F,cert⟩ := nr j
    exact ⟨e.map D,e.map T,e.map F,cert.image_l Z ZE e.map e.inj e.full⟩
  have emptyE t : ¬ E.mem t (e.map z) := fun ht => by
    obtain ⟨y,hy,_⟩ := (e.full z t).mp ht
    exact hz y hy
  have domain y : M.mem y R ↔ Fn0_d w w y :=
    (real.2 y).trans ⟨fn0_of_function_l K,fn0_function_l K⟩
  have domain' y : E.mem y S ↔ Fn0_d (e.map w) (e.map w) y :=
    (real'.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP ZE),fn0_function_l (ZF.modelsKP ZE)⟩
  have lo : ψ.read A R v ↔ φ.truth (Kh_counted_d w) A₀ A₁ x :=
    steel_hc_bi_compile_correct Z c.omega dc hz zw domain s₀ s₁ φ p q τ v x idx nr
  have hi : ψ.read B S (e.map ∘ v) ↔ φ.truth (Kh_counted_d (e.map w)) B₀ B₁ (e.map ∘ x) :=
    steel_hc_bi_compile_correct ZE real'.1 dcE emptyE (e.mem.mpr zw) domain' s₀' s₁'
      φ p q τ (e.map ∘ v) (e.map ∘ x) (idx.image_l Z ZE e.map e.inj e.full c.omega) ne
  obtain ⟨r,pk⟩ := kq_raw_encode_l Z c.digits v vr
  have pk' := steel_raw_image Z ZE e c.digits pk
  have d' := kq_digits_image_l Z ZE e.map e.inj e.full c.digits
  obtain ⟨κ,X,Q,F,T,U₀,_,_,rows,read,read'⟩ := steel_bi_query C c g e ground real real' qs ψ w c.wL
  have t₀ := (read _ pk.real_l.1).trans (steel_read_raw_of_pack Z c.digits (ψ.read A R) pk)
  have t₁ := (read' _ pk'.real_l.1).trans (steel_read_raw_of_pack ZE d' (ψ.read B S) pk')
  have eq := Iff.intro (Tp_projection_d.image_l Z ZE e.map e.inj e.full rows.pair)
    (tp_projection_reflect_l Z ZE e.map e.inj e.full c.omega real'.1 dc rows.pair rows.words rows.tree
      (fn0_function_l K pk.real_l.1))
  exact lo.symm.trans (t₀.symm.trans (eq.trans (t₁.trans hi)))

#print axioms steel_bi_query
#print axioms steel_hc_bi_compile_correct
#print axioms steel_hc_two_formula_truth
end UltimateL.Intro.WeakCollapse.ReflectingMeasures
