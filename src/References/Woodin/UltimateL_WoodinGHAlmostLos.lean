import UltimateL_WoodinGHAlmostChoice
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLos

/-! Adapt the representative induction from YesMetaZFC's
NormalUltrapowerTruth and NormalUltrapowerLos to ZF. At existential
steps intersect with the large set on which the selector works. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {κ U : M.Domain} (choice : GhAlmostChoice Z κ U)
include choice

theorem gh_nu_witness {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m J κ) (o A : M.Domain)
    (truth : ∀ ξ, M.mem ξ A → Nu_point_d K (.existsE φ) r o ξ) :
    ∃ s : Nu_rep_m J κ, ∃ D, M.mem D U ∧ ∀ ξ x, M.mem ξ D → M.mem ξ A → Rd_entry_d ξ x s.graph →
      ∃ w : Fin n → M.Domain, (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
        Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ := by
  let ψ : BinarySchema (n+2) := {
    code := closedₛ[⟨⟨⟨rfl, rfl⟩, nu_witness_closed_l φ hφ _ _ _ (fun _ => rfl) rfl rfl⟩,
      ⟨⟨rfl, rfl⟩, by simp -implicitDefEqProofs⟩⟩] .disj
      (.conj (.mem (.bound 1) (.bound 2)) (nu_witness_m φ (fun i => .bound i.succ.succ.succ.succ) (.bound 1) .newest))
      (.conj (.neg (.mem (.bound 1) (.bound 2))) (Formula.extensionalEq .newest (.bound 3))) }
  let ρ : Env M (n+2) := ⟨Fin.cases A (Fin.cases o (fun i => (r i).graph)), fun _ => o⟩
  have read ξ x : ψ.denote ρ ξ x ↔ (M.mem ξ A ∧ ∃ w : Fin n → M.Domain,
      (∀ i, Rd_entry_d ξ (w i) (r i).graph) ∧
      Definitional.Semantics.satisfies Semantics.interpretation (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) φ) ∨
      (¬M.mem ξ A ∧ x = o) := by
    simp only [ψ, schema_eval, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, nu_witness_sat_l K, Formula.satisfies_neg_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  obtain_dep ⟨B, f, D, hf, du, spec⟩ := choice ψ ρ (fun ξ _ => by
    by_cases hξ : M.mem ξ A
    · obtain_dep ⟨w, hw, x, hx⟩ := truth ξ hξ
      refine ⟨x, (read ξ x).mpr (.inl ⟨hξ, w, hw, ?_⟩)⟩
      have eq : (⟨w, fun _ => o⟩ : Env M n).push x = (⟨Fin.cases x w, fun _ => o⟩ : Env M (n+1)) := by
        apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
        exact funext (Fin.cases rfl (fun _ => rfl))
      exact eq ▸ hx
    · exact ⟨o, (read ξ o).mpr (.inr ⟨hξ, rfl⟩)⟩)
  exact ⟨⟨f, hf.1, hf.2.1⟩, D, du, fun ξ x ξd hξ h => ((read ξ x).mp (spec ξ x ξd h)).elim And.right (fun h => (h.1 hξ).elim)⟩

variable (ultra : Maximal_d (ℳ := M) κ U)
local_alias "hU" => nu_filter_l Z ultra
include ultra

theorem gh_nu_exists {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m J κ) (o : M.Domain) :
    Nu_holds_d Z (fun a => M.mem a U) (.existsE φ) r o ↔ ∃ s : Nu_rep_m J κ, Nu_holds_d Z (fun a => M.mem a U) φ (Fin.cases s r) o := by
  constructor
  · rintro ⟨A, hA, truth⟩
    obtain_dep ⟨s, D, du, values⟩ := gh_nu_witness Z choice φ hφ r o A truth
    obtain ⟨B, bu, ba, bd⟩ := ultra.1.2.2.2 A D hA du
    refine ⟨s, B, bu, fun ξ ξb => ?_⟩
    have hξ := ba ξ ξb
    obtain_dep ⟨x, hx⟩ := s.total_l J (hU.bounds A hA ξ hξ)
    obtain_dep ⟨w, hw, ht⟩ := values ξ x (bd ξ ξb) hξ hx
    exact ⟨Fin.cases x w, Fin.cases hx hw, ht⟩
  · rintro ⟨s, A, hA, truth⟩
    refine ⟨A, hA, fun ξ hξ => ?_⟩
    obtain_dep ⟨w, hw, ht⟩ := truth ξ hξ
    refine ⟨fun i => w i.succ, fun i => hw i.succ, w 0, ?_⟩
    have eq : (⟨fun i => w i.succ, fun _ => o⟩ : Env M n).push (w 0) = (⟨w, fun _ => o⟩ : Env M (n+1)) := by
      apply congrArg (fun b => (⟨b, fun _ => o⟩ : Env M (n+1)))
      exact funext (Fin.cases rfl (fun _ => rfl))
    exact eq.symm ▸ ht

theorem gh_nu_all {n : Nat} (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m J κ) (o : M.Domain) :
    Nu_holds_d Z (fun a => M.mem a U) (.forallE φ) r o ↔ ∀ s : Nu_rep_m J κ, Nu_holds_d Z (fun a => M.mem a U) φ (Fin.cases s r) o := by
  have same (w : Fin n → M.Domain) :
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.forallE φ) ↔
      Definitional.Semantics.satisfies Semantics.interpretation (⟨w, fun _ => o⟩ : Env M n) (.neg (.existsE (.neg φ))) := by
    change (∀ x, _) ↔ ¬ ∃ x, ¬ _
    exact ⟨fun h ⟨x, hx⟩ => hx (h x), fun h x => Classical.byContradiction (fun hx => h ⟨x, hx⟩)⟩
  rw [nu_holds_equiv_l Z _ _ r o same,
    nu_holds_neg_l Z hU (.existsE (.neg φ)) hφ,
    gh_nu_exists Z choice ultra (.neg φ) hφ]
  simp only [not_exists, nu_holds_neg_l Z hU φ hφ, Classical.not_not]

theorem gh_nu_los_rep
    {Q : Structure.{0}} (q : Nu_rep_m J κ → Q.Domain) (onto : Function.Surjective q)
    (mem : ∀ f g, Q.mem (q f) (q g) ↔ Nu_pred_atom_d J (fun a => M.mem a U) M.mem f g)
    {n : Nat} (φ : Formula 0 n) (hφ : φ.FreeClosed)
    (r : Fin n → Nu_rep_m J κ) (ρ : Env Q n)
    (values : ∀ i, ρ.bound i = q (r i)) (o : M.Domain) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ φ ↔ Nu_holds_d Z (fun a => M.mem a U) φ r o := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hφ
  case truth => exact ⟨fun _ => nu_holds_true_l Z hU r o, fun _ => True.intro⟩
  case falsum => exact ⟨False.elim, fun h => nu_holds_false_l Z hU r o h⟩
  case mem s t =>
    cases s with
    | free i => cases hφ.1
    | bound i =>
      cases t with
      | free j => cases hφ.2
      | bound j =>
        change Q.mem (ρ.bound i) (ρ.bound j) ↔ _
        rw [values i, values j]
        exact (mem (r i) (r j)).trans (nu_holds_mem_l Z hU r o i j).symm
  case atom s h ts => exact (Nat.not_lt_zero _ h).elim
  case neg φ ih =>
    exact (not_congr (ih hφ r ρ values)).trans (nu_holds_neg_l Z hU φ hφ r o).symm
  case conj φ ψ ih jh =>
    exact (and_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans (nu_holds_and_l Z hU φ ψ r o).symm
  case disj φ ψ ih jh =>
    exact (or_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_or_l Z hU φ ψ hφ.1 hφ.2 r o).symm
  case imp φ ψ ih jh =>
    exact (imp_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_imp_l Z hU φ ψ hφ.1 hφ.2 r o).symm
  case iff φ ψ ih jh =>
    exact (iff_congr (ih hφ.1 r ρ values) (jh hφ.2 r ρ values)).trans
      (nu_holds_iff_l Z hU φ ψ hφ.1 hφ.2 r o).symm
  case existsE φ ih =>
    apply Iff.trans ?_ (gh_nu_exists Z choice ultra φ hφ r o).symm
    change (∃ a, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push a) φ) ↔ _
    constructor
    · rintro ⟨a,ha⟩
      obtain ⟨s,rfl⟩ := onto a
      exact ⟨s,by balance [Iff.mp, ih, Fin.cases, ρ.push, q, Eq.refl]⟩
    · rintro ⟨s,hs⟩
      exact ⟨q s,by balance [Iff.mpr, ih, Fin.cases, ρ.push, q, Eq.refl]⟩
  case forallE φ ih =>
    apply Iff.trans ?_ (gh_nu_all Z choice ultra φ hφ r o).symm
    change (∀ a, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push a) φ) ↔ _
    constructor
    · intro h s
      balance [Iff.mp, ih, Fin.cases, ρ.push, q, Eq.refl, h]
    · intro h a
      obtain ⟨s,rfl⟩ := onto a
      balance [Iff.mpr, ih, Fin.cases, ρ.push, q, Eq.refl, h]

#print axioms gh_nu_witness
#print axioms gh_nu_exists
#print axioms gh_nu_all
#print axioms gh_nu_los_rep
end UltimateL.Intro.RankMarker
