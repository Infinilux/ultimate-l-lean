import UltimateL_WoodinSealing
import UltimateL_CountableMaximalityInternal
import UltimateL_FullMaximalityInternal

/-!
# The original maximality argument in the two Section 3 applications

These entry points use the internal bounded-quotient proofs of §2.1.
They leave the Steel comparisons, the original matching assertion of §3.7,
and the separate weak-sealing citation explicit.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
open UltimateL.CoveringInternal

universe u

private theorem high_ranks_for_original (c : Context.{u}) : UnboundedInaccessibles c.C :=
  high_of_woodins c.C c.omega ((wd_proper_axiom_sat_l (pairs c.C) c.C.1).mpr c.pc)

/-- The §2.1 maximality test for the actual countable-tower presentation. -/
theorem countable_maximality_for_trace (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) :
    CountableMaximality c.C w.order w.generic c.omega w.rank w.carrier a := by
  obtain ⟨e,onto⟩ := c.count
  exact countable_maximality_internal c.C w.order w.generic c.omega c.woodin w.rank w.carrier a
    e onto (high_ranks_for_original c) c.sc

/-- The §2.1 maximality test for the actual full-tower presentation. -/
theorem full_maximality_for_tower (c : Context.{u}) {V P U : c.M.Domain} {J : c.M.Domain → Prop}
    (order : ∀ a b, Entry_d c.M a b U ↔ c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b)
    (g : Generic_d c.M P U P J) (rank : V_d (pairs c.C) c.δ V)
    (carrier : Ft_carrier_d (pairs c.C) c.w V P)
    (a : FullPresentation c.C order g c.omega rank carrier) :
    FullMaximality c.C order g c.omega rank carrier a := by
  obtain ⟨e,onto⟩ := c.count
  exact full_maximality_internal c.C order g c.omega rank carrier a e onto
    (high_ranks_for_original c) c.sc

/-- The remaining inputs to §3.7 after proving maximality. Matching is
not a citation and is not asserted here to follow from Steel or weak sealing. -/
structure TraceRemainingTests : Prop where
  steel : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C w.order w.generic a (w := c.w) R Γ
  matching : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic) (r g : (extension_l c.M
      (ZFC.models_zf_l c.C) w.P w.U w.P w.J).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (preserves_zf_l
      (ct_order_l (ZFC.models_zf_l c.C) w.carrier w.order)
      (ZFC.models_zf_l c.C) w.generic))) (a.i.map (a.j c.w)) r →
    TopGamma (M := extension_l c.M (ZFC.models_zf_l c.C) w.P w.U w.P w.J)
      (a.i.map (a.j c.w)) r g → Nonempty (Match c w a.e r g)
  weak : ∀ (c : Context.{u}) (h : Collapse c)
    (u R Γ : (Collapse.extension c h).Domain),
    Baire_d (kp_pair_l (ZF.modelsKP (Collapse.zf c h))) u R →
      TopGamma (M := Collapse.extension c h) u R Γ → Trace R Γ

theorem TraceRemainingTests.tests (tests : TraceRemainingTests.{u}) : TraceTests.{u} :=
  ⟨countable_maximality_for_trace,tests.steel,tests.matching,tests.weak⟩

/-- The remaining inputs to §3.4 are the two forms of Steel's comparison. -/
structure TowerSteelTests : Prop where
  countable : ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ
  full : ∀ (c : Context.{u}) {V P U : c.M.Domain} {J : c.M.Domain → Prop}
    (order : ∀ a b, Entry_d c.M a b U ↔ c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b)
    (g : Generic_d c.M P U P J) (rank : V_d (pairs c.C) c.δ V)
    (carrier : Ft_carrier_d (pairs c.C) c.w V P)
    (a : FullPresentation c.C order g c.omega rank carrier) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      FullSteel c.C order g c.omega rank carrier a R Γ

theorem TowerSteelTests.tests (tests : TowerSteelTests.{u}) : TowerTests.{u} := by
  refine ⟨fun c w a R Γ real good => ⟨countable_maximality_for_trace c w a,
    tests.countable c w a R Γ real good⟩, ?_⟩
  intro c V P U J order g rank carrier a R Γ real good
  exact ⟨full_maximality_for_tower c order g rank carrier a,
    tests.full c order g rank carrier a R Γ real good⟩

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "I" => pairs C

theorem theorem37_sc_of_remaining (h : TraceRemainingTests.{u}) {w δ R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) : Trace R Γ :=
  theorem37_sc C h.tests sc pc real good

theorem theorem34_sc_of_steel (h : TowerSteelTests.{u}) {w δ V P U R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  theorem34_sc C h.tests sc pc rank real good order carrier

#print axioms theorem37_sc_of_remaining
#print axioms theorem34_sc_of_steel
end UltimateL.Sealing

