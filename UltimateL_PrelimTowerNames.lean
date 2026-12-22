import UltimateL_PrelimRankNames

/-! # Specializing the bounded-name theorem to both towers (2.17) -/

namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω κ α β σ γ τ W V B R z b : M.Domain} {G : M.Domain → Prop}


open YesMetaZFC.SetTheory.Stationary
variable {k : Kind} {δ P : M.Domain}

/-- A generic extension with its actual ground inclusion. The bound
is simultaneous for every uncountable cardinal above the forcing. -/
theorem name_windows (O : Cond_order_d M B R z) (g : Generic_d M B R z G) :
    ∃ (b : M.Domain) (e : M.Domain → (extension_l M Z B R z G).Domain),
      G b ∧ (∀ a t, Check_d M b a t → Qval_d M B R z G t (e a)) ∧
      Function.Injective e ∧
      (∀ a y, (extension_l M Z B R z G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ y, (extension_l M Z B R z G).IsOrdinal y ↔ ∃ α, M.IsOrdinal α ∧ e α = y) ∧
      ∀ ω κ W, M.IsOmega ω → M.mem ω κ → M.IsCardinal I κ → V_d I κ W → M.mem B W →
        ∃ Y, V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))) (e κ) Y ∧
          ∀ x, (extension_l M Z B R z G).mem x Y ↔
            ∃ t, M.mem t W ∧ Qval_d M B R z G t x := by
  obtain ⟨b, gb⟩ := g.inhabited
  obtain ⟨e, ec, ef, ei, ord⟩ := check_map_ordinals_l O Z g gb
  refine ⟨b, e, gb, ec, ei, ef, ord, ?_⟩
  intro ω κ W hw above card ground low
  let ZE := preserves_zf_l O Z g
  obtain ⟨Y, rank⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP ZE)) ZE
    ((ord (e κ)).mpr ⟨κ, card.1, rfl⟩)
  exact ⟨Y, rank, cardinal_name_cover Z hw above card ground low O g gb e ei ef ec rank⟩

/-- Every tower condition lies in V_δ, hence the entire forcing carrier
belongs to any strictly higher rank level. -/
theorem Tower.in_window (T : Tower I k ω δ V P R)
    (above : M.mem δ κ) (rank : V_d I κ W) : M.mem P W :=
  v_subset_mem_l I rank (ZF.v_mem_l I Z T.rank rank above)
    (fun p hp => (T.carrier.refines.valid p hp).1)

/-- The name reduction used in Claim 2.17.4. In particular, the forcing
carrier need not have size less than δ. -/
theorem Tower.name_cover (T : Tower I k ω δ V P R)
    (above : M.mem ω κ) (card : M.IsCardinal I κ) (lt : M.mem δ κ)
    (ground : V_d I κ W) (g : Generic_d M P R P G) :
    ∃ (b : M.Domain) (e : M.Domain → (extension_l M Z P R P G).Domain) (Y : (extension_l M Z P R P G).Domain),
      G b ∧ (∀ a t, Check_d M b a t → Qval_d M P R P G t (e a)) ∧
      Function.Injective e ∧
      (∀ a y, (extension_l M Z P R P G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l T.order Z g))) (e κ) Y ∧
      ∀ x, (extension_l M Z P R P G).mem x Y ↔ ∃ t, M.mem t W ∧ Qval_d M P R P G t x := by
  obtain ⟨b, e, gb, ec, ei, ef, _, all⟩ := name_windows Z T.order g
  obtain ⟨Y, rank, read⟩ := all ω κ W T.omega above card ground (T.in_window Z lt ground)
  exact ⟨b, e, Y, gb, ec, ei, ef, rank, read⟩

end UltimateL.Prelim
