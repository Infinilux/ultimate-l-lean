import UltimateL_ForcedSealingScoped
import UltimateL_OriginalMaximalityWiring
import UltimateL_SteelFullProof

/-!
# The remaining countable-tower comparison in Poveda §3.4

The original maximality argument and the proved full-tower comparison
are combined here. Only the countable tower's reverse inclusion remains
an explicit input to the theorem covering both towers.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u

/-- The countable-tower comparison on all externally countable ZFC
structures, with no external well-foundedness requirement. -/
def CountableTowerSteel : Prop :=
  ∀ (c : Context.{u}) (s : Window c)
    (a : CountablePresentation c.C s.order s.generic) (R Γ : c.M.Domain),
    Baire_d (pairs c.C) c.w R → TopGamma (M := c.M) c.w R Γ →
      SteelInclusion c.C s.order s.generic a (w := c.w) R Γ

/-- The full field follows from the existing proof without a
well-foundedness or countability premise. -/
theorem TowerSteelTests.ofCountable (h : CountableTowerSteel.{u}) : TowerSteelTests.{u} := by
  refine ⟨h, ?_⟩
  intro c V P U J order g rank carrier a R Γ real good
  exact full_steel c.C order g c.omega rank carrier a c.sc good

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "I" => pairs C

/-- For either tower, §3.4 reduces to the countable tower's reverse
inclusion. In the conclusion, the original ground model is arbitrary. -/
theorem theorem34_sc_of_countable_steel (h : CountableTowerSteel.{u}) {w δ V P U R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P ∨ Ct_carrier_d I w V P) :
    ∃ W, TowerData C w δ P U W ∧ ForcedSealing C P U W Γ :=
  theorem34_sc_of_steel C (TowerSteelTests.ofCountable h) sc pc rank real good order carrier

/-- The full-tower instance of §3.4 for every forcing condition of an
arbitrary ZFC ground. The diagram is read at the actual rank `V_δ`;
there is no countable-tower comparison or external well-foundedness premise. -/
theorem theorem34_full_sc {w δ V P U R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (carrier : Ft_carrier_d I w V P) :
    TowerData C w δ P U V ∧ ForcedSealing C P U V Γ := by
  have tests : TowerScopeInputs.{u} true := by
    refine ⟨Context.woodin, (fun eq => nomatch eq), ?_⟩
    intro c V P U J order g rank carrier a R Γ real good
    exact ⟨full_maximality_for_tower c order g rank carrier a,
      full_steel c.C order g c.omega rank carrier a c.sc good⟩
  have data : TowerData C w δ P U V := ⟨order,V,rank,.inl ⟨carrier,rfl⟩⟩
  exact ⟨data, forced_sealing_scoped C (ft_order_l (ZFC.models_zf_l C) carrier order)
    tests sc pc real good data (fun _ => rank)⟩

#print axioms TowerSteelTests.ofCountable
#print axioms theorem34_sc_of_countable_steel
#print axioms theorem34_full_sc

end UltimateL.Sealing
