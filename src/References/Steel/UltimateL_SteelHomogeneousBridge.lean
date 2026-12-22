import UltimateL_SteelBranch
import UltimateL_SteelBoth

/-!
# Common-branch homogeneity and cofinality reductions for countable Steel

1. `CommonBranch`, `not_descent_of_commonBranch`, `not_badBranch_of_commonBranch`:
   under `WellFounded M.mem`, a coherent common branch along an infinite `Step`-chain
   rules out any internal `Descent` / `BadBranch` witness.
2. `RangePairsOn`, `CoverDominates`, `rangePairs_of_dominates`,
   `CountableTowerTreeSelectionOn`, `countable_steel_of_selection_on`:
   cofinality reduction restricting `RangePairs` / `CountableTowerTreeSelection`
   to any `Cr_force_cover_d`-dominating subclass of forcings.
-/

namespace UltimateL.Sealing.Measure

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality

universe u t
variable {M : Structure.{u}} {ι : Type t}

/-- Coherent-branch (Martin–Steel homogeneity / countable completeness) property
along an external infinite chain of one-point extensions `c`. -/
def CommonBranch (X p : M.Domain) (b : ι → M.Domain) (c : Nat → ι) : Prop :=
  ∀ A : Nat → M.Domain,
    (∀ k, M.mem (A k) (b (c (k + 1)))) →
    ∃ z : Nat → M.Domain,
      (∀ k, M.mem (z k) X) ∧
      (∀ k, M.mem (z (k + 1)) (A k)) ∧
      (∀ k, Rd_entry_d (M := M) (z (k + 1)) (z k) p)

/-- Easy direction of the Martin–Steel equivalence: if every sequence of
measure-one sets along an infinite `Step`-chain has a coherent branch,
then no internal `Descent` witness can exist when `M.mem` is well-founded. -/
theorem not_descent_of_commonBranch (wf : WellFounded M.mem)
    {w X p : M.Domain} {r b : ι → M.Domain} {next : ι → ι → Prop}
    (fp : Fn0_d (M := M) X X p)
    (c : Nat → ι) (hchain : ∀ k, next (c k) (c (k + 1)))
    (cb : CommonBranch (M := M) X p b c) :
    ¬ Descent (M := M) w X r b next (fun _ _ => p) := by
  rintro ⟨Y, f, _oy, _code, ff, drops⟩
  have hdrop : ∀ k, ∃ A, M.mem A (b (c (k + 1))) ∧
      ∀ x, M.mem x A → Lower (M := M) p (f (c k)) (f (c (k + 1))) x :=
    fun k => drops (c k) (c (k + 1)) (hchain k)
  let A : Nat → M.Domain := fun k => Classical.choose (hdrop k)
  have hA_mem : ∀ k, M.mem (A k) (b (c (k + 1))) :=
    fun k => (Classical.choose_spec (hdrop k)).1
  have hA_low : ∀ k x, M.mem x (A k) → Lower (M := M) p (f (c k)) (f (c (k + 1))) x :=
    fun k => (Classical.choose_spec (hdrop k)).2
  obtain ⟨z, hzX, hzA, hzp⟩ := cb A hA_mem
  have hv_ex : ∀ k, ∃ v, M.mem v Y ∧ Rd_entry_d (M := M) (z k) v (f (c k)) :=
    fun k => (ff (c k)).2.1 (z k) (hzX k)
  let v : Nat → M.Domain := fun k => Classical.choose (hv_ex k)
  have hv_edge : ∀ k, Rd_entry_d (M := M) (z k) (v k) (f (c k)) :=
    fun k => (Classical.choose_spec (hv_ex k)).2
  have hdesc : ∀ k, M.mem (v (k + 1)) (v k) := by
    intro k
    obtain ⟨y, u, v', hy, hu, hv', hlt⟩ := hA_low k (z (k + 1)) (hzA k)
    have hy_eq : y = z k := unique_edge fp hy (hzp k)
    subst y
    have hu_eq : u = v k := unique_edge (ff (c k)) hu (hv_edge k)
    have hv_eq : v' = v (k + 1) := unique_edge (ff (c (k + 1))) hv' (hv_edge (k + 1))
    rw [← hu_eq, ← hv_eq]
    exact hlt
  have no_desc : ∀ x, Acc M.mem x → ∀ k, v k ≠ x := by
    intro x hacc
    induction hacc with
    | intro x _ ih =>
        intro k hkx
        exact ih (v (k + 1)) (hkx ▸ hdesc k) (k + 1) rfl
  exact no_desc (v 0) (wf.apply (v 0)) 0 rfl

/-- Corollary stated directly for `BadBranch` via `branch_iff`. -/
theorem not_badBranch_of_commonBranch (wf : WellFounded M.mem)
    {w X Q p G S x : M.Domain} {r b : ι → M.Domain}
    (cover : Covers (M := M) w r) (fg : Fn0_d (M := M) w S G)
    (read : ∀ n, Rd_entry_d (M := M) (r n) (b n) G)
    (fp : Fn0_d (M := M) X X p)
    (c : Nat → ι) (hchain : ∀ k, Step (M := M) Q x (r (c k)) (r (c (k + 1))))
    (cb : CommonBranch (M := M) X p b c) :
    ¬ BadBranch (M := M) w X Q p G x := by
  intro hbad
  have hd := (branch_iff cover fg read).mp hbad
  exact not_descent_of_commonBranch wf fp c hchain cb hd

end UltimateL.Sealing.Measure

namespace UltimateL.Sealing

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u v

/-- `RangePairs` restricted to a subclass `C` of forcing posets in `N`. -/
def RangePairsOn {N : Structure.{u}} {D : Structure.{v}}
    (CD : D.Models ZFC) (i : FullMap N D)
    (C : N.Domain → N.Domain → Prop) (w : N.Domain) (A : D.Domain) : Prop :=
  ∀ P Q, Cond_order_d N P Q P → C P Q →
    ∃ H Y F T S,
      D.IsOrdinal H ∧
      D.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) Y (i.map w) H ∧
      Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) (i.map w) Y F ∧
      Tree_d (M := D) F T ∧ Tree_d (M := D) F S ∧
      (∀ x, Fn0_d (i.map w) (i.map w) x →
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) (i.map w) (i.map w) Y F T x ↔ D.mem x A) ∧
        (Tp_projection_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CD))) (i.map w) (i.map w) Y F S x ↔ ¬ D.mem x A)) ∧
      Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w) Y F T S ∧
      (∃ t, i.map t = T) ∧ ∃ s, i.map s = S

/-- Dominance hypothesis stating that every forcing `(P, Q)` in `N` is covered
by some `(P', Q')` in `C` with respect to `Cr_force_cover_d` in `D`. -/
def CoverDominates {N : Structure.{u}} {D : Structure.{v}}
    (i : FullMap N D) (C : N.Domain → N.Domain → Prop) (w : N.Domain) : Prop :=
  ∀ P Q, Cond_order_d N P Q P →
    ∃ P' Q', Cond_order_d N P' Q' P' ∧ C P' Q' ∧
      ∀ Y F T S,
        Cr_force_cover_d (M := D) (i.map P') (i.map Q') (i.map w) Y F T S →
        Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w) Y F T S

/-- Cofinality reduction: if `C` dominates all forcings in `N` for `Cr_force_cover_d`,
then `RangePairsOn` suffices for full `RangePairs`. -/
theorem rangePairs_of_dominates {N : Structure.{u}} {D : Structure.{v}}
    (CD : D.Models ZFC) (i : FullMap N D)
    {C : N.Domain → N.Domain → Prop} {w : N.Domain} {A : D.Domain}
    (dom : CoverDominates i C w)
    (onC : RangePairsOn CD i C w A) :
    RangePairs CD i w A := by
  intro P Q ord
  obtain ⟨P', Q', ord', hC, pull⟩ := dom P Q ord
  obtain ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, cov', ht, hs⟩ := onC P' Q' ord' hC
  exact ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, pull Y F T S cov', ht, hs⟩

/-- Restricted `CountableTowerTreeSelection` asking for `RangePairs` only on a
dominating subclass `C` of forcings in each quotient model `N`. -/
def CountableTowerTreeSelectionOn
    (C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop) : Prop :=
  ∀ (c : Context.{u}), WellFounded c.M.mem →
    ∀ (s : Window c)
      (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
      Baire_d (pairs c.C) c.w R →
      let D := extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J
      let CD := preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order) c.C s.generic
      CoverDominates a.i C (a.j c.w) ∧
      ∀ A, D.MemberSubset A (a.i.map (a.j R)) →
        UniversalBaire (M := D) (a.i.map (a.j c.w)) (a.i.map (a.j R)) A →
        RangePairsOn CD a.i C (a.j c.w) A

theorem countable_steel_of_selection_on
    {C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop}
    (sel : CountableTowerTreeSelectionOn.{u} C)
    (c : Context.{u}) (wf : WellFounded c.M.mem) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain)
    (real : Baire_d (pairs c.C) c.w R) (good : TopGamma (M := c.M) c.w R Γ) :
    SteelInclusion c.C s.order s.generic a (w := c.w) R Γ := by
  have hsel : CountableTowerTreeSelection.{u} := by
    intro c' wf' s' a' R' real' A sub ub
    obtain ⟨dom, onC⟩ := sel c' wf' s' a' R' real'
    exact rangePairs_of_dominates
      (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c'.C) s'.carrier s'.order) c'.C s'.generic)
      a'.i dom (onC A sub ub)
  exact countable_steel_of_selection hsel c wf s a R Γ real good

end UltimateL.Sealing
