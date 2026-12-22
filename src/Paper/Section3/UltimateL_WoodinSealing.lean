import UltimateL_WoodinSupercompact
import UltimateL_ForcedSealing

/-!
# Applying §3 with the chosen supercompact, without an extra Woodin assumption

The cardinal used here is the very same δ as in the statement. The
countable tests range over *all* countable ZFC structures, not just
externally well-founded ones. The open inputs for §3.4 are exactly
maximality and Steel for each tower in this scope. For §3.7, in
addition to those two inputs for the countable tower only, we still
require a matching collapse and weak sealing after that collapse.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

theorem Context.woodin (c : Context.{u}) : Woodin_d (pairs c.C) c.δ :=
  SC.woodin (C := c.C) c.sc c.pc

/-- Only the two tower tests, with both directions explicit. -/
structure TowerTests : Prop where
  countable : ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      CountableMaximality c.C s.order s.generic c.omega s.rank s.carrier a ∧
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ
  full : ∀ (c : Context.{u}) {V P U : c.M.Domain} {J : c.M.Domain → Prop}
    (order : ∀ a b, Entry_d c.M a b U ↔ c.M.mem a P ∧ c.M.mem b P ∧ Ft_le_d (M := c.M) a b)
    (g : Generic_d c.M P U P J) (rank : V_d (pairs c.C) c.δ V)
    (carrier : Ft_carrier_d (pairs c.C) c.w V P)
    (a : FullPresentation c.C order g c.omega rank carrier) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      FullMaximality c.C order g c.omega rank carrier a ∧
      FullSteel c.C order g c.omega rank carrier a R Γ

theorem TowerTests.inputs (tests : TowerTests.{u}) : TowerInputs.{u} :=
  ⟨Context.woodin,tests.countable,tests.full⟩

/-- The hypotheses for §3.7. The Woodin bound is derived internally. -/
structure TraceTests : Prop where
  maximality : ∀ (c : Context.{u}) (w : Window c)
    (a : CountablePresentation c.C w.order w.generic),
    CountableMaximality c.C w.order w.generic c.omega w.rank w.carrier a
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

theorem TraceTests.inputs (tests : TraceTests.{u}) : NativeInputs.{u} :=
  ⟨Context.woodin,tests.maximality,tests.steel,tests.matching,tests.weak⟩

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "I" => pairs C
variable {P U : M.Domain}

/-- Both towers; no stronger ground-model cardinal hypothesis. -/
theorem theorem34_sc (h : TowerTests.{u}) {w δ V R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  theorem34_forced C h.inputs sc pc rank real good order carrier

/-- The trace assertion in the original model. -/
theorem theorem37_sc (h : TraceTests.{u}) {w δ R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ) :
    Trace R Γ :=
  native_trace C h.inputs sc pc real good

end UltimateL.Sealing
