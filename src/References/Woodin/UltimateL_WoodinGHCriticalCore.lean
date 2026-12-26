import UltimateL_WoodinGHCriticalLaw
import UltimateL_WoodinGHCriticalPair
import UltimateL_WoodinGHMovingRoot

/-! Bounded HC test for the first ordinal with no injection into omega coded by the moving source. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax

variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

variable {N Z₁ a' d₁ X' Y' P' Q' L' t' n' w' h' p' A' J' K' ξ η δ : M.Domain}

variable {κ κ' τ γ σ : M.Domain}

variable (real : Baire_d J w R) (hc : ∀ z, M.mem z H ↔ Kh_counted_d w z)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable (ne : Nonempty {z // M.mem z H})
local_alias "N₀" => rt_model_l H ne

/-- Parameters in order are the source, omega and the proposed first ordinal. -/
noncomputable def ghCriticalCore : Formula 1 3 :=
  .conj (.mem (.bound 2) .newest)
    (.conj (Formula.forallMem .newest (.neg (co_inj0_m (.bound 3) (.bound 2) .newest)))
      (Formula.forallMem (.bound 2) (Formula.existsMem (.bound 1) (co_inj0_m (.bound 1) (.bound 3) .newest))))

theorem gh_critical_core_closed : ghCriticalCore.FreeClosed := by
  exact ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,co_inj0_m_freeClosed _ _ _ rfl rfl rfl⟩,
    ⟨rfl,rfl⟩,⟨rfl,rfl⟩,co_inj0_m_freeClosed _ _ _ rfl rfl rfl⟩

theorem gh_critical_core_delta : ghCriticalCore.IsDelta0 :=
  .conj (.mem ..) (.conj (.forallMem _ (.neg (co_inj0_delta_l ..)))
    (.forallMem _ (.existsMem _ (co_inj0_delta_l ..))))

set_option maxHeartbeats 2800000 in
theorem gh_critical_core_read (η : Env M 3) (ok : M.IsOrdinal (η.bound 2)) :
    Formula.satisfies η ghCriticalCore ↔ GhCriticalFirst Z (η.bound 0) (η.bound 1) (η.bound 2) := by
  simp only [ghCriticalCore,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff,
    co_inj0_sat_l Z.1,co_inj0_iff_l K]
  exact ⟨fun ⟨kc,no,yes⟩ => ⟨kc,ok,no,yes⟩,fun ⟨kc,_,no,yes⟩ => ⟨kc,no,yes⟩⟩

#print axioms gh_critical_core_closed
#print axioms gh_critical_core_delta
#print axioms gh_critical_core_read
end UltimateL.Intro.RankMarker
