import UltimateL_QuotientRegular
import UltimateL_CollapseTrace
import YesMetaZFC.Model.SetTheory.Source.Basic
import YesMetaZFC.SetTheory.InnerModel.Separation.Formula

/-!
# The inverse collapse really is elementary in the Project language

Translate every ordinary closed Project formula into the membership
part of the side-condition language. The result works even for an
externally ill-founded ambient structure. This is not reflection of
all nonstandard internal formula codes.
-/
namespace UltimateL.CoveringInternal

open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal
open YesMetaZFC.SetTheory.Definitional.Project
open UltimateL.Prelim

universe u

section Reading

variable {M : Structure.{u}} {A : M.Domain}
    {ne : Nonempty {x // M.mem x A}} {n s : Nat}

theorem read_push (ρ : Env (rt_model_l A ne) n) (x : (rt_model_l A ne).Domain) :
    (fun i => ((ρ.push x).bound i).val) = Prelim.push x.val (fun i => (ρ.bound i).val) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  simp only [Env.push, fin_cases_succ, push_succ]

theorem read_exists (r : M.Domain → M.Domain → Prop)
    (ρ : Env (rt_model_l A ne) n) (ψ : Form (n + 1)) :
    Sat M r A (.ex ψ) (fun i => (ρ.bound i).val) ↔
    ∃ x : (rt_model_l A ne).Domain, Sat M r A ψ (fun i => ((ρ.push x).bound i).val) := by
  simp only [Sat, read_push]
  exact ⟨fun ⟨x, hx, sat⟩ => ⟨⟨x, hx⟩, sat⟩, fun ⟨x, sat⟩ => ⟨_, x.property, sat⟩⟩

/-- Every free-closed, stage-zero Project formula has a translation
uniform in the model. Stage-zero terms have no extra predicate symbols. -/
theorem read_core (φ : Formula s n) (zero : s = 0) (hc : φ.FreeClosed) :
    ∃ ψ : Form n, ∀ {M : Structure.{u}} {A : M.Domain}
      {ne : Nonempty {x // M.mem x A}} (r : M.Domain → M.Domain → Prop)
      (ρ : Env (rt_model_l A ne) n),
      Sat M r A ψ (fun i => (ρ.bound i).val) ↔
      Definitional.Semantics.satisfies Semantics.interpretation ρ φ := by
  induction φ <;> simp only [Definitional.Formula.FreeClosed] at hc
  case falsum =>
    refine ⟨.ex (.neg (.eq 0 0)), ?_⟩
    intros
    simp [Sat, Definitional.Semantics.satisfies]
  case truth =>
    refine ⟨.neg (.ex (.neg (.eq 0 0))), ?_⟩
    intros
    simp [Sat, Definitional.Semantics.satisfies]
  case mem x y =>
    obtain ⟨i, rfl⟩ := rt_term_l x hc.1
    obtain ⟨j, rfl⟩ := rt_term_l y hc.2
    exact ⟨.mem i j, fun _ _ => Iff.rfl⟩
  case atom r hr ts => exact (Nat.not_lt_zero _ (zero ▸ hr)).elim
  case neg φ ih =>
    obtain ⟨ψ, ok⟩ := ih hc
    exact ⟨.neg ψ, fun r ρ => not_congr (ok r ρ)⟩
  case conj φ θ ih jh =>
    obtain ⟨ψ, ok⟩ := ih hc.1
    obtain ⟨χ, yes⟩ := jh hc.2
    exact ⟨.conj ψ χ, fun r ρ => and_congr (ok r ρ) (yes r ρ)⟩
  case disj φ θ ih jh =>
    obtain ⟨ψ, ok⟩ := ih hc.1
    obtain ⟨χ, yes⟩ := jh hc.2
    refine ⟨.neg (.conj (.neg ψ) (.neg χ)), ?_⟩
    intro N B h r ρ
    simp only [Sat, Definitional.Semantics.satisfies, ok r ρ, yes r ρ]
    exact ⟨fun h => Classical.byContradiction fun bad => h ⟨fun l => bad (Or.inl l), fun r => bad (Or.inr r)⟩,
      fun h p => h.elim p.1 p.2⟩
  case imp φ θ ih jh =>
    obtain ⟨ψ, ok⟩ := ih hc.1
    obtain ⟨χ, yes⟩ := jh hc.2
    refine ⟨.neg (.conj ψ (.neg χ)), ?_⟩
    intro N B h r ρ
    simp only [Sat, Definitional.Semantics.satisfies, ok r ρ, yes r ρ]
    exact ⟨fun h p => Classical.byContradiction fun q => h ⟨p, q⟩,
      fun h p => p.2 (h p.1)⟩
  case iff φ θ ih jh =>
    obtain ⟨ψ, ok⟩ := ih hc.1
    obtain ⟨χ, yes⟩ := jh hc.2
    refine ⟨.conj (.neg (.conj ψ (.neg χ))) (.neg (.conj χ (.neg ψ))), ?_⟩
    intro N B h r ρ
    simp only [Sat, Definitional.Semantics.satisfies, ok r ρ, yes r ρ]
    exact ⟨fun h => ⟨fun p => Classical.byContradiction fun q => h.1 ⟨p, q⟩,
      fun p => Classical.byContradiction fun q => h.2 ⟨p, q⟩⟩,
      fun h => ⟨fun p => p.2 (h.mp p.1), fun p => p.2 (h.mpr p.1)⟩⟩
  case existsE φ ih =>
    obtain ⟨ψ, ok⟩ := ih hc
    refine ⟨.ex ψ, ?_⟩
    intro N B h r ρ
    exact (read_exists r ρ ψ).trans (exists_congr fun x => ok r (ρ.push x))
  case forallE φ ih =>
    obtain ⟨ψ, ok⟩ := ih hc
    refine ⟨.neg (.ex (.neg ψ)), ?_⟩
    intro N B h r ρ
    rw [Sat, read_exists r ρ]
    simp only [Sat, Definitional.Semantics.satisfies, ok r, not_exists, Classical.not_not]

theorem read_project (φ : Formula 1 n) (hc : φ.FreeClosed) :
    ∃ ψ : Form n, ∀ {M : Structure.{u}} {A : M.Domain}
      {ne : Nonempty {x // M.mem x A}} (r : M.Domain → M.Domain → Prop)
      (ρ : Env (rt_model_l A ne) n),
      Sat M r A ψ (fun i => (ρ.bound i).val) ↔ Formula.satisfies ρ φ := by
  obtain ⟨ψ, ok⟩ := read_core.{u} (source_core_l φ) rfl (source_core_closed_l _ hc)
  exact ⟨ψ, fun r ρ => (ok r ρ).trans (source_core_sat_l φ ρ)⟩

end Reading

end UltimateL.CoveringInternal
