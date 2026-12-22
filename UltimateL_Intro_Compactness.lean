import UltimateL_Intro_Definable
import YesMetaZFC.Model.Henkin.ProofTheoryCore

/-!
# Compactness for a single set parameter in the pure membership language

One parameter must work for *all* instances of a scheme. We cannot
interchange ∀φ ∃a with ∃a ∀φ. Instead we use finite conjunctions and
Henkin completeness. The auxiliary structures have an extra self-member
to name the parameter; they are NOT models of foundation. The non-self-
member part is a full substructure and satisfies ZFC.
-/

namespace UltimateL.Intro
open YesMetaZFC SetTheory Definitional.Project
universe u v

/-- Given a finite family of requirements of the form base or image,
choose only finitely many indices for the image part. -/
private theorem finite_preimage {X : Type u} {Y : Type v}
    (base : Y → Prop) (keep : X → Prop) (f : X → Y)
    (L : List Y) (h : ∀ y, y ∈ L → base y ∨ ∃ x, keep x ∧ y = f x) :
    ∃ S : List X, (∀ x, x ∈ S → keep x) ∧
      ∀ y, y ∈ L → base y ∨ ∃ x, x ∈ S ∧ y = f x := by
  induction L with
  | nil => exact ⟨ ([] : List X), by simp, by simp⟩
  | cons y L ih =>
    obtain ⟨S, ks, bs⟩ := ih (fun z hz => h z (List.mem_cons_of_mem y hz))
    rcases h y (List.mem_cons_self ..) with b | ⟨x, kx, hx⟩
    · refine ⟨S, ks, ?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact .inl b
      · exact bs z hz
    · refine ⟨x :: S, ?_, ?_⟩
      · intro t ht
        rcases List.mem_cons.mp ht with rfl | ht
        · exact kx
        · exact ks t ht
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact .inr ⟨x, List.mem_cons_self .., hx⟩
        · rcases bs z hz with b | ⟨t, ht, eq⟩
          · exact .inl b
          · exact .inr ⟨t, List.mem_cons_of_mem _ ht, eq⟩

theorem finite_axioms {T : SetTheory.Theory} {s : Sentence} (p : Derives T s) :
    ∃ L : List Sentence, (∀ φ, φ ∈ L → T φ) ∧ Derives (fun φ => φ ∈ L) s := by
  obtain ⟨sup⟩ := Logic.FirstOrder.Derives.finiteTheorySupport p
  obtain ⟨L, hs, cover⟩ := finite_preimage (fun _ => False) T fo_sentence sup.sentences
    (fun v hv => .inr (sup.subset v hv))
  exact ⟨L, hs, Logic.FirstOrder.Derives.theory_weaken
    (fun {v} hv => (cover v hv).resolve_left id) sup.derivation⟩

private theorem ext_derives {T : SetTheory.Theory} (he : T Axioms.extensionality) :
    Derives T Axioms.extensionality := by
  have h := Logic.FirstOrder.Derives.theory_axiom
    (free := []) (Γ := []) (T := fo_theory T)
    (show fo_theory T (fo_sentence Axioms.extensionality) from ⟨_, he, rfl⟩)
  simpa [Logic.FirstOrder.Formula.fromSentence, Logic.FirstOrder.Renaming.emptyFree] using! h

/-- Project-level compactness for theories containing extensionality.
No assumption about externally well-founded models is made. -/
theorem compact {T : SetTheory.Theory} (he : T Axioms.extensionality)
    (fin : ∀ L : List Sentence, (∀ φ, φ ∈ L → T φ) →
      ∃ M : Structure.{0}, M.Models (fun φ => φ ∈ L)) :
    ∃ M : Structure.{0}, M.Models T := by
  let bot : Sentence := Sentence.ofFormula .falsum (by trivial)
  have nd : ¬Derives T bot := by
    intro d
    obtain ⟨L, sub, pr⟩ := finite_axioms d
    obtain ⟨M, hm⟩ := fin L sub
    exact FirstOrderSemantics.consistent_l hm pr
  obtain ⟨M, hm, _⟩ := (FirstOrderSemantics.not_derives_iff_countermodel_l
    (ext_derives he)).mp nd
  exact ⟨M, hm⟩

namespace Pointed
variable {M : Structure.{u}} {W : Structure.{v}}

/-- A named point is a non-self-member in a self-member. -/
set_predicate Named / named_m (x) in W :=
  ⟪x ∉ x ∧ ∃ m, m ∈ m ∧ x ∈ m⟫

set_predicate Frame / frame_m () bound in W :=
  ⟪(∀ x, x ∉ x → ∀ y ∈ x, y ∉ y) ∧
    ∃ p, Named(p) ∧ ∀ q, Named(q) → Formula.satisfies_extensionalEq_iff_eq(q,p)⟫

noncomputable def frame : Sentence := Sentence.ofFormula frame_m frame_m_freeClosed

theorem frame_iff (ex : Extensional W) : W.SatisfiesSentence frame ↔ Frame (W := W) := by
  obtain ⟨w⟩ := W.nonempty
  exact (sat_at _ (fun _ => w)).symm.trans
    (Frame_sp_rule ex ⟨Fin.elim0, fun _ => w⟩)

noncomputable def carrier : UnarySchema 1 :=
  ⟨closedₛ .neg (.mem .newest .newest)⟩

theorem carrier_iff (p x : W.Domain) : Member (M := W) carrier p x ↔ ¬ W.mem x x := by
  simp only [Member, carrier, schema_eval, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff]
  rfl

structure View (M : Structure.{u}) (W : Structure.{v}) (a : M.Domain)
    (e : M.Domain → W.Domain) : Prop where
  base : ClassMap (M := W) (N := M) carrier (e a) e
  named : ∀ x, Named (W := W) x ↔ x = e a

/-- Add a single self-member with the indicated parameter as its only
other member. It serves solely as a name in the compactness proof. -/
def mark (M : Structure.{u}) (a : M.Domain) : Structure.{u} where
  Domain := Option M.Domain
  nonempty := ⟨none⟩
  mem
    | none, none => True
    | some x, none => x = a
    | none, some _ => False
    | some x, some y => M.mem x y

theorem mark_extensional (ex : Extensional M) (a : M.Domain) :
    Extensional (mark M a) := by
  constructor
  intro x y h
  cases x <;> cases y
  · rfl
  · exact False.elim ((h none).mp trivial)
  · exact False.elim ((h none).mpr trivial)
  · exact congrArg some (ex.eq_of_same_members _ _ (fun z => h (some z)))

theorem mark_view (C : M.Models ZFC) (a : M.Domain) : View M (mark M a) a some := by
  have nf := KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l C))
  refine ⟨⟨fun _ _ eq => Option.some.inj eq, ?_, ?_⟩, ?_⟩
  · intro x y
    cases y with
    | none => exact ⟨False.elim, fun ⟨_, _, eq⟩ => by cases eq⟩
    | some y =>
      exact ⟨fun h => ⟨y, h, rfl⟩, fun ⟨_, h, eq⟩ => Option.some.inj eq ▸ h⟩
  · intro x
    refine (carrier_iff (W := mark M a) (some a) x).trans ?_
    cases x with
    | none => exact ⟨fun h => (h trivial).elim, fun ⟨_, eq⟩ => by cases eq⟩
    | some x => exact ⟨fun _ => ⟨x, rfl⟩, fun _ => nf x⟩
  · intro x
    constructor
    · rintro ⟨n, m, hm, hx⟩
      cases m with
      | some m => exact (nf m hm).elim
      | none =>
        cases x with
        | none => exact (n trivial).elim
        | some x => exact congrArg some (show x = a from hx)
    · rintro rfl
      exact ⟨nf a, none, trivial, rfl⟩

theorem mark_frame (C : M.Models ZFC) (a : M.Domain) : (mark M a).SatisfiesSentence frame := by
  apply (frame_iff (mark_extensional C.1 a)).mpr
  have v := mark_view C a
  refine ⟨?_, some a, (v.named _).mpr rfl, fun q hq => (v.named q).mp hq⟩
  intro x nx y hy
  obtain ⟨z, rfl⟩ := (v.base.range x).mp ((carrier_iff _ _).mpr nx)
  obtain ⟨t, _, eq⟩ := (v.base.full z y).mp hy
  exact (carrier_iff _ _).mp ((v.base.range _).mpr ⟨t, eq⟩)

theorem recover (h : Frame (W := W)) :
    ∃ (N : Structure.{v}) (a : N.Domain) (e : N.Domain → W.Domain), View N W a e := by
  obtain ⟨tr, p, nam, uniq⟩ := h
  let N : Structure.{v} :=
    { Domain := {x : W.Domain // ¬ W.mem x x}, nonempty := ⟨⟨p,nam.1⟩⟩,
      mem := fun x y => W.mem x.val y.val }
  refine ⟨N, ⟨p, nam.1⟩, Subtype.val, ⟨fun _ _ eq => Subtype.ext eq, ?_, ?_⟩, ?_⟩
  · exact fun x y => ⟨fun hy => ⟨⟨y, tr _ x.property y hy⟩, hy, rfl⟩,
      fun ⟨_, hx, eq⟩ => eq ▸ hx⟩
  · exact fun x => (carrier_iff _ _).trans
      ⟨fun nx => ⟨⟨x, nx⟩, rfl⟩, fun ⟨z, eq⟩ => eq ▸ z.property⟩
  · exact fun x => ⟨uniq x, fun eq => eq.symm ▸ nam⟩

theorem View.extensional {a : M.Domain} {e : M.Domain → W.Domain}
    (h : View M W a e) (ex : Extensional W) : Extensional M := by
  constructor
  intro x y same
  apply h.base.inj
  apply ex.eq_of_same_members
  intro z
  rw [h.base.full, h.base.full]
  exact exists_congr fun i => and_congr (same i) Iff.rfl

/-- Ask a formula about the non-self-member part, filling all its open
slots with the uniquely named point. We only use arities zero and one. -/
noncomputable def ask {n} (p : Formula 1 n) (cp : p.FreeClosed) : Sentence :=
  Sentence.ofFormula (.existsE (.conj (named_m .newest)
    (rel carrier p .newest (fun _ => .newest))))
    ⟨named_m_freeClosed _ rfl, rel_closed carrier p cp _ _ rfl (fun _ => rfl)⟩

variable {a : M.Domain} {e : M.Domain → W.Domain} (h : View M W a e)
include h in
theorem View.ask_iff {n} (p : Formula 1 n) (cp : p.FreeClosed) :
    W.SatisfiesSentence (ask p cp) ↔
      Formula.satisfies (⟨fun _ => a, fun _ => a⟩ : Env M n) p := by
  let ρ : Env W 0 := ⟨Fin.elim0, fun _ => e a⟩
  let η : Env M n := ⟨fun _ => a, fun _ => a⟩
  have read := h.base.rel_sat p cp .newest (fun _ => .newest)
    (ρ.push (e a)) η rfl (fun _ => rfl)
  rw [← sat_at _ ρ.free]
  constructor
  · intro sat
    obtain ⟨x, hx, hp⟩ := (Formula.satisfies_exists_iff _ _).mp sat
    obtain rfl := (h.named x).mp ((Named_sp_rule (ρ.push x) .newest).mp hx)
    exact read.mp hp
  · intro sat
    exact (Formula.satisfies_exists_iff _ _).mpr ⟨e a,
      (Named_sp_rule (ρ.push (e a)) .newest).mpr ((h.named _).mpr rfl), read.mpr sat⟩

noncomputable def askSentence (φ : Sentence) : Sentence := ask φ.formula φ.freeClosed
noncomputable def askTest (q : Test) : Sentence := ask q.erase q.closed

include h in
theorem View.askSentence_iff (φ : Sentence) :
    W.SatisfiesSentence (askSentence φ) ↔ M.SatisfiesSentence φ := by
  apply (h.ask_iff φ.formula φ.freeClosed).trans
  exact (Formula.closed_env_l φ.formula φ.freeClosed
    (ρ := ⟨fun _ => a, fun _ => a⟩) (η := ⟨Fin.elim0, fun _ => a⟩)
    (funext fun i => i.elim0)).trans (sat_at φ _)

include h in
theorem View.askTest_iff (q : Test) :
    W.SatisfiesSentence (askTest q) ↔ Holds (M := M) q a := h.ask_iff _ _

def ground : SetTheory.Theory := fun s =>
  s = Axioms.extensionality ∨ s = frame ∨ ∃ φ, ZFC φ ∧ s = askSentence φ

theorem mark_ground (C : M.Models ZFC) (a : M.Domain) : (mark M a).Models ground := by
  have ex := mark_extensional C.1 a
  refine ⟨ex, ?_⟩
  rintro s (rfl | rfl | ⟨φ, hz, rfl⟩)
  · rw [Structure.satisfiesSentence_iff]
    intro f
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ex]
    exact ex.eq_of_same_members
  · exact mark_frame C a
  · exact ((mark_view C a).askSentence_iff φ).mpr (C.2 φ hz)

end Pointed

/-- One-parameter compactness: if every finite fragment has a *single*
parameter in some ZFC model, some (possibly different) model has a
single parameter realizing the entire family. -/
theorem parameter_compactness (P : Test → Prop)
    (fin : ∀ L : List Test, (∀ q, q ∈ L → P q) →
      ∃ M : Structure.{0}, M.Models ZFC ∧ ∃ a, ∀ q, q ∈ L → Holds (M := M) q a) :
    ∃ M : Structure.{0}, M.Models ZFC ∧ ∃ a, ∀ q, P q → Holds (M := M) q a := by
  let T : SetTheory.Theory := fun s =>
    Pointed.ground s ∨ ∃ q, P q ∧ s = Pointed.askTest q
  have ff (S : List Sentence) (sub : ∀ s, s ∈ S → T s) :
      ∃ M : Structure.{0}, M.Models (fun s => s ∈ S) := by
    obtain ⟨L, lk, cover⟩ := finite_preimage Pointed.ground P Pointed.askTest S sub
    obtain ⟨M, C, a, ok⟩ := fin L lk
    have g := Pointed.mark_ground C a
    refine ⟨_, g.1, ?_⟩
    intro s hs
    rcases cover s hs with gr | ⟨q, hq, rfl⟩
    · exact g.2 s gr
    · exact ((Pointed.mark_view C a).askTest_iff q).mpr (ok _ hq)
  obtain ⟨W, hw⟩ := compact (T := T) (.inl (.inl rfl)) ff
  obtain ⟨N, a, e, view⟩ := Pointed.recover
    ((Pointed.frame_iff hw.1).mp (hw.2 _ (.inl (.inr (.inl rfl)))))
  have C : N.Models ZFC := ⟨view.extensional hw.1, fun φ hφ =>
    (view.askSentence_iff φ).mp (hw.2 _ (.inl (.inr (.inr ⟨φ, hφ, rfl⟩))))⟩
  exact ⟨N, C, a, fun q hq => (view.askTest_iff q).mp (hw.2 _ (.inr ⟨q, hq, rfl⟩))⟩

end UltimateL.Intro
