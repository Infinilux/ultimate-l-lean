import UltimateL_SteelFullProof

/-! The full-tower instance of Theorem 3.4, including its forcing
quantifiers. No selection assumption for countable towers is used. -/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro
universe u

theorem full_reverse_wf : WFFullSteel.{u} := by
  intro c _ _ _ _ _ order g rank car a R Γ _ good
  exact full_steel c.C order g c.omega rank car a c.sc good

variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "I" => pairs C

/-- Equality Γ∞ᴶ = j(Γ∞) forced by every condition. The actual diagram
rank is Vδ. No external countability of the ground is required. -/
theorem theorem34_full_wf (wf : WellFounded M.mem) {w δ V P U R Γ : M.Domain}
    (sc : SupercompactAt I δ) (pc : Wd_proper_d I)
    (rank : V_d I δ V) (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (order : ∀ a b, Entry_d M a b U ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (car : Ft_carrier_d I w V P) :
    TowerData C w δ P U V ∧ ForcedSealing C P U V Γ := by
  have data : TowerData C w δ P U V := ⟨order,V,rank,.inl ⟨car,rfl⟩⟩
  exact ⟨data,forced_image_at C wf true (ft_order_l (ZFC.models_zf_l C) car order)
    (fun _ => .inr ⟨rank,full_reverse_wf⟩) sc pc real good data⟩

#print axioms theorem34_full_wf
end UltimateL.Sealing
