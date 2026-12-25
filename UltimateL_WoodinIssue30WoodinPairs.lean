import UltimateL_WoodinIssue30TowerClub
import UltimateL_WoodinIssue30CanonicalCollapse

/-!
# Issue 30: uniform tree pairs from the two point tests

At one Woodin choose both the collapse size and the transitive
source internally. At a limit of Woodins choose the tested Woodin
after the requested size. No external bound on the parameters, no
prescribed θ, no regularity of the limit and no precollected family
of trees are required.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


variable {n : Nat} {φ : UnarySchema n} {a : Env M n}
  {w δ Λ R A : M.Domain}

theorem issue30_probes_at_woodin
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (real : Baire_d I w R) (wd : Woodin_d I δ)
    (defn : Issue30Defines φ a w A) (agree : Issue30TwoStep C φ a w δ)
    (tower : Issue30TowerTest C φ a w δ) :
    Issue30CollapsePairs C δ w R A := by
  intro k hk
  obtain ⟨κ,gt,kd,wk,reg,_⟩ := woodin_inaccessible_above_l I C real.1 wd hk
  obtain ⟨θ,kt,td,_,regθ,strθ⟩ := woodin_inaccessible_above_l I C real.1 wd kd
  exact ⟨κ,⟨reg.isCardinal,wk⟩,gt,
    issue30_local_pair_countable C count real wd defn agree tower wk kt td regθ strθ⟩

theorem issue30_pair_at_woodin
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (real : Baire_d I w R) (wd : Woodin_d I δ)
    (defn : Issue30Defines φ a w A) (agree : Issue30TwoStep C φ a w δ)
    (tower : Issue30TowerTest C φ a w δ) :
    ∃ Ω Q K V W, M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P δ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W := by
  have probes := issue30_probes_at_woodin C count real wd defn agree tower
  obtain ⟨w',_,hw',above,reg,_,_,_⟩ := wd
  obtain rfl := hw'.eq_l Z.1 real.1
  exact issue30_pair_of_collapse C reg.isCardinal.1 above probes

theorem issue30_pair_at_limit
    (count : ∃ u : Nat → M.Domain, Function.Surjective u)
    (real : Baire_d I w R) (ord : M.IsOrdinal Λ) (wl : M.mem w Λ)
    (defn : Issue30Defines φ a w A)
    (cofinal : ∀ k, M.mem k Λ → ∃ δ, M.mem k δ ∧ M.mem δ Λ ∧ Woodin_d I δ ∧
      Issue30TwoStep C φ a w δ ∧ Issue30TowerTest C φ a w δ) :
    ∃ Ω Q K V W, M.IsOrdinal Ω ∧ GroundPair Z w R A Ω Q K V W ∧
      ∀ P U, M.CardinalLess I P Λ → Cond_order_d M P U P →
        QComplements (M:=M) P U w Q K V W := by
  apply issue30_pair_of_collapse C ord wl
  intro k hk
  obtain ⟨δ,kd,_,wd,agree,tower⟩ := cofinal k hk
  exact issue30_probes_at_woodin C count real wd defn agree tower k kd

#print axioms issue30_probes_at_woodin
#print axioms issue30_pair_at_woodin
#print axioms issue30_pair_at_limit
end UltimateL.Intro.WeakCollapse
