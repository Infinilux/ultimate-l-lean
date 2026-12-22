import UltimateL_SteelHomogeneousBridge
import UltimateL_SteelTowerAlgebra
import UltimateL_SteelAssembly

/-!
# Algebra of `CoverDominates`, `RangePairsOn`, and `CountableTowerTreeSelectionOn → WFSteel`

Builds on `UltimateL_SteelHomogeneousBridge`, `UltimateL_SteelTowerAlgebra`, and
`UltimateL_SteelAssembly` to prove:

1. Closure properties of `CoverDominates` (reflexivity on all orders,
   monotonicity, relative transitivity via `CoverDominatesOn`, union closure,
   and restriction to valid `Cond_order_d` pairs).
2. Transport and congruence of `RangePairsOn` (`rangePairsOn_congr_on_image`,
   `rangePairsOn_mono`, `rangePairs_iff_rangePairsOn_of_dominates`).
3. Pointwise and global corollaries to `LocalTrees`, `D.mem A (a.i.map (a.j Γ))`,
   `CountableTowerTreeSelection`, and `WFSteel`.
-/

namespace UltimateL.Sealing.CoverDominatesAlgebra

open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
open UltimateL.Sealing.TowerAlgebra

universe u v

section Closure
variable {N : Structure.{u}} {D : Structure.{v}} (i : FullMap N D) (w : N.Domain)

/-- Relative dominance: every forcing in `C₁` is covered (for `Cr_force_cover_d`
in `D`) by some forcing in `C₂`. -/
def CoverDominatesOn (C₁ C₂ : N.Domain → N.Domain → Prop) : Prop :=
  ∀ P Q, Cond_order_d N P Q P → C₁ P Q →
    ∃ P' Q', Cond_order_d N P' Q' P' ∧ C₂ P' Q' ∧
      ∀ Y F T S,
        Cr_force_cover_d (M := D) (i.map P') (i.map Q') (i.map w) Y F T S →
        Cr_force_cover_d (M := D) (i.map P) (i.map Q) (i.map w) Y F T S

/-- Reflexivity: the class of all forcing orders dominates itself. -/
theorem coverDominates_all :
    CoverDominates i (fun P Q => Cond_order_d N P Q P) w := by
  intro P Q ord
  exact ⟨P, Q, ord, ord, fun _ _ _ _ h => h⟩

/-- Monotonicity: enlarging a dominating class preserves `CoverDominates`. -/
theorem coverDominates_mono {C C' : N.Domain → N.Domain → Prop}
    (hsub : ∀ P Q, C P Q → C' P Q) (dom : CoverDominates i C w) :
    CoverDominates i C' w := by
  intro P Q ord
  obtain ⟨P', Q', ord', hC, pull⟩ := dom P Q ord
  exact ⟨P', Q', ord', hsub P' Q' hC, pull⟩

/-- Transitivity: if `C₁` dominates all forcings and `C₂` dominates `C₁`,
then `C₂` dominates all forcings. -/
theorem coverDominates_trans {C₁ C₂ : N.Domain → N.Domain → Prop}
    (dom₁ : CoverDominates i C₁ w) (dom₂ : CoverDominatesOn i w C₁ C₂) :
    CoverDominates i C₂ w := by
  intro P Q ord
  obtain ⟨P₁, Q₁, ord₁, h₁, pull₁⟩ := dom₁ P Q ord
  obtain ⟨P₂, Q₂, ord₂, h₂, pull₂⟩ := dom₂ P₁ Q₁ ord₁ h₁
  exact ⟨P₂, Q₂, ord₂, h₂, fun Y F T S h => pull₁ Y F T S (pull₂ Y F T S h)⟩

/-- Union closure (left). -/
theorem coverDominates_union_left {C₁ C₂ : N.Domain → N.Domain → Prop}
    (dom : CoverDominates i C₁ w) :
    CoverDominates i (fun P Q => C₁ P Q ∨ C₂ P Q) w :=
  coverDominates_mono i w (fun _ _ h => Or.inl h) dom

/-- Union closure (right). -/
theorem coverDominates_union_right {C₁ C₂ : N.Domain → N.Domain → Prop}
    (dom : CoverDominates i C₂ w) :
    CoverDominates i (fun P Q => C₁ P Q ∨ C₂ P Q) w :=
  coverDominates_mono i w (fun _ _ h => Or.inr h) dom

/-- Restricting `C` to valid `Cond_order_d` pairs preserves `CoverDominates`. -/
theorem coverDominates_inter_order {C : N.Domain → N.Domain → Prop}
    (dom : CoverDominates i C w) :
    CoverDominates i (fun P Q => Cond_order_d N P Q P ∧ C P Q) w := by
  intro P Q ord
  obtain ⟨P', Q', ord', hC, pull⟩ := dom P Q ord
  exact ⟨P', Q', ord', ⟨ord', hC⟩, pull⟩

/-- Transitivity for relative dominance itself. -/
theorem coverDominatesOn_trans {C₁ C₂ C₃ : N.Domain → N.Domain → Prop}
    (d₁₂ : CoverDominatesOn i w C₁ C₂) (d₂₃ : CoverDominatesOn i w C₂ C₃) :
    CoverDominatesOn i w C₁ C₃ := by
  intro P Q ord h₁
  obtain ⟨P₂, Q₂, ord₂, h₂, pull₁⟩ := d₁₂ P Q ord h₁
  obtain ⟨P₃, Q₃, ord₃, h₃, pull₂⟩ := d₂₃ P₂ Q₂ ord₂ h₂
  exact ⟨P₃, Q₃, ord₃, h₃, fun Y F T S h => pull₁ Y F T S (pull₂ Y F T S h)⟩

end Closure

section RangePairsOnTransport
variable {N : Structure.{u}} {D : Structure.{v}}
    (CD : D.Models ZFC) (i : FullMap N D)

/-- Full `RangePairs` trivially restricts to `RangePairsOn` for any subclass `C`. -/
theorem rangePairsOn_of_rangePairs {C : N.Domain → N.Domain → Prop}
    {w : N.Domain} {A : D.Domain} (rp : RangePairs CD i w A) :
    RangePairsOn CD i C w A :=
  fun P Q ord _ => rp P Q ord

/-- Under `CoverDominates i C w`, `RangePairs` is equivalent to `RangePairsOn`. -/
theorem rangePairs_iff_rangePairsOn_of_dominates {C : N.Domain → N.Domain → Prop}
    {w : N.Domain} {A : D.Domain} (dom : CoverDominates i C w) :
    RangePairs CD i w A ↔ RangePairsOn CD i C w A :=
  ⟨rangePairsOn_of_rangePairs CD i, rangePairs_of_dominates CD i dom⟩

/-- Shrinking the forcing subclass preserves `RangePairsOn`. -/
theorem rangePairsOn_mono {C C' : N.Domain → N.Domain → Prop}
    (hsub : ∀ P Q, C' P Q → C P Q) {w : N.Domain} {A : D.Domain}
    (onC : RangePairsOn CD i C w A) :
    RangePairsOn CD i C' w A :=
  fun P Q ord hC' => onC P Q ord (hsub P Q hC')

/-- Relative-dominance transport of `RangePairsOn`: if `C₂` dominates `C₁`,
then `RangePairsOn` on `C₂` implies `RangePairsOn` on `C₁`. -/
theorem rangePairsOn_of_dominatesOn {C₁ C₂ : N.Domain → N.Domain → Prop}
    {w : N.Domain} {A : D.Domain}
    (dom : CoverDominatesOn i w C₁ C₂)
    (onC₂ : RangePairsOn CD i C₂ w A) :
    RangePairsOn CD i C₁ w A := by
  intro P Q ord h₁
  obtain ⟨P', Q', ord', h₂, pull⟩ := dom P Q ord h₁
  obtain ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, cov', ht, hs⟩ := onC₂ P' Q' ord' h₂
  exact ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, pull Y F T S cov', ht, hs⟩

/-- Congruence of `RangePairsOn` for sets agreeing on all extension reals. -/
theorem rangePairsOn_congr_on_image {C : N.Domain → N.Domain → Prop}
    {w : N.Domain} {A B : D.Domain}
    (agree : ∀ x, Fn0_d (M := D) (i.map w) (i.map w) x → (D.mem x A ↔ D.mem x B))
    (hA : RangePairsOn CD i C w A) :
    RangePairsOn CD i C w B := by
  intro P Q ord hC
  obtain ⟨H, Y, F, T, S, oh, prod, space, pos, neg, sec, cov, ht, hs⟩ := hA P Q ord hC
  refine ⟨H, Y, F, T, S, oh, prod, space, pos, neg, ?_, cov, ht, hs⟩
  intro x fx
  have h := sec x fx
  have eq := agree x fx
  exact ⟨h.1.trans eq, h.2.trans (not_congr eq)⟩

end RangePairsOnTransport

section WFSteelCorollaries

/-- Global reduction: `CountableTowerTreeSelectionOn` for any dominating
subclass `C` yields the full `CountableTowerTreeSelection`. -/
theorem selection_of_selection_on
    {C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop}
    (sel : CountableTowerTreeSelectionOn.{u} C) :
    CountableTowerTreeSelection.{u} := by
  intro c wf s a R real A sub ub
  obtain ⟨dom, onC⟩ := sel c wf s a R real
  exact rangePairs_of_dominates
    (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order) c.C s.generic)
    a.i dom (onC A sub ub)

/-- Direct corollary to `WFSteel`: combines `countable_steel_of_selection_on`
with the already-verified full-tower proof `full_reverse_wf`. -/
theorem wfSteel_of_selection_on
    {C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop}
    (sel : CountableTowerTreeSelectionOn.{u} C) :
    WFSteel.{u} :=
  steel_of_selection (selection_of_selection_on sel)

/-- Pointwise bridge: `CoverDominates` + `RangePairsOn` for a single set `A`
yields `LocalTrees` in the countable-tower quotient `N`. -/
theorem localTrees_of_range_on_tower
    {C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop}
    (c : Context.{u}) (wf : WellFounded c.M.mem)
    (s : Window c) (a : CountablePresentation c.C s.order s.generic)
    {R Γ : c.M.Domain} (real : Baire_d (pairs c.C) c.w R)
    (good : TopGamma (M := c.M) c.w R Γ)
    {A : (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).Domain}
    (dom : CoverDominates a.i C (a.j c.w))
    (onC : RangePairsOn
      (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order) c.C s.generic)
      a.i C (a.j c.w) A) :
    LocalTrees
      (ZFC.models_zf_l (ft_models_zfc_l c.C c.omega s.rank
        (Ct_carrier_d.refines_l (pairs c.C) s.carrier) s.order s.generic))
      a.i (a.j c.w) A :=
  localTrees_of_range_tower c wf s a real good (rangePairs_of_dominates _ a.i dom onC)

/-- Pointwise membership in `a.i.map (a.j Γ)` from `CoverDominates` + `RangePairsOn`
for a single extension set `A`. -/
theorem mem_image_gamma_of_range_on_tower
    {C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop}
    (c : Context.{u}) (wf : WellFounded c.M.mem)
    (s : Window c) (a : CountablePresentation c.C s.order s.generic)
    {R Γ : c.M.Domain} (real : Baire_d (pairs c.C) c.w R)
    (good : TopGamma (M := c.M) c.w R Γ)
    {A : (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).Domain}
    (sub : (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).MemberSubset
      A (a.i.map (a.j R)))
    (dom : CoverDominates a.i C (a.j c.w))
    (onC : RangePairsOn
      (preserves_zfc_l (ct_order_l (ZFC.models_zf_l c.C) s.carrier s.order) c.C s.generic)
      a.i C (a.j c.w) A) :
    (extension_l c.M (ZFC.models_zf_l c.C) s.P s.U s.P s.J).mem A (a.i.map (a.j Γ)) :=
  mem_image_gamma_of_range_tower c wf s a real good sub (rangePairs_of_dominates _ a.i dom onC)

/-- If `C` uniformly dominates every countable-tower quotient, then
`CountableTowerTreeSelection` and `CountableTowerTreeSelectionOn C` are equivalent. -/
theorem selection_iff_selection_on
    {C : ∀ {N : Structure.{u}}, N.Domain → N.Domain → Prop}
    (hdom : ∀ (c : Context.{u}), WellFounded c.M.mem →
      ∀ (s : Window c) (a : CountablePresentation c.C s.order s.generic) (R : c.M.Domain),
        Baire_d (pairs c.C) c.w R → CoverDominates a.i C (a.j c.w)) :
    CountableTowerTreeSelection.{u} ↔ CountableTowerTreeSelectionOn.{u} C := by
  constructor
  · intro sel c wf s a R real
    refine ⟨hdom c wf s a R real, ?_⟩
    intro A sub ub
    exact rangePairsOn_of_rangePairs _ a.i (sel c wf s a R real A sub ub)
  · exact selection_of_selection_on

end WFSteelCorollaries

end UltimateL.Sealing.CoverDominatesAlgebra
