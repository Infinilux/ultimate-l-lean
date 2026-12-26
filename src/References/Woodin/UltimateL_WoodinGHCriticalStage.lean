import UltimateL_WoodinGHCriticalCore
import UltimateL_WoodinGHMovingCompetition

/-! Sharing the same witness to both the moving-code test and the critical-ordinal test. -/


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

/-- On (B,a,ω,y,r,κ) the original moving test forgets only κ. -/
def ghCriticalStart (i : Fin 6) : Fin 6 := (ghMovingStart i).castSucc
def ghCriticalBase (i : Fin 6) : Fin 6 := (ghMovingBase i).castSucc
def ghCriticalSlot (i : Fin 3) : Fin 6 := [0,2,5].get i

noncomputable def ghCriticalStage : Formula 1 3 :=
  .existsE (.conj (omega0_m .newest) (.existsE (.existsE
    (.conj ((ghEchoFront ghMoveRud true).rename ghCriticalBase)
      (.conj ((ghEchoFront φ false).rename ghCriticalStart)
        (.conj (ghMovingTail.rename ghCriticalStart) (ghCriticalCore.rename ghCriticalSlot)))))))

include cl in
theorem gh_critical_stage_closed : (ghCriticalStage φ).FreeClosed := by
  have old := gh_moving_test_closed φ cl
  have tail : ghMovingTail.FreeClosed :=
    (Definitional.Formula.freeClosed_rename ghMovingStart ghMovingTail).mp old.2.2.2
  exact ⟨omega0_m_freeClosed _ rfl,
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_front_closed _ gh_move_rud_closed true),
    (Definitional.Formula.freeClosed_rename ..).mpr (gh_echo_front_closed φ cl false),
    (Definitional.Formula.freeClosed_rename ..).mpr tail,
    (Definitional.Formula.freeClosed_rename ..).mpr gh_critical_core_closed⟩

include cl real dc hc in
set_option maxHeartbeats 4500000 in
theorem gh_critical_stage_read (η : Env N₀ 3) (ok : M.IsOrdinal (η.bound 2).val) :
    Formula.satisfies η (ghCriticalStage φ) ↔
      ∃ a B, GhMovingAt Z φ w (η.bound 0).val (η.bound 1).val a B ∧
        GhCriticalFirst Z B w (η.bound 2).val := by
  have tr := gh_hc_space_transitive hc
  let u : N₀.Domain := ⟨w,(hc w).mpr (gh_counted_omega_reals Z real.1).1⟩
  have omega (v : N₀.Domain) :
      Formula.satisfies (η.push v) (omega0_m .newest) ↔ v.val = w :=
    (rt_model_delta_l tr ne (omega0_delta_l .newest) (η.push v)).trans
      ((omega0_sat_l Z.1 _ _).trans (omega0_iff_l (ZF.models_kpi_l Z) real.1))
  have base (a B : N₀.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta ghMoveRud true)
      (Env.reindex (((η.push u).push a).push B) ghCriticalBase)).trans
        (gh_echo_front_read Z real.1 _ gh_move_rud_closed true _)
  have front (a B : N₀.Domain) :=
    (rt_model_delta_l tr ne (gh_echo_front_delta φ false)
      (Env.reindex (((η.push u).push a).push B) ghCriticalStart)).trans
        (gh_echo_front_read Z real.1 φ cl false _)
  have tail (a B : N₀.Domain) (wb : M.mem w B.val) :=
    gh_moving_tail_read Z dc real hc ne
      (Env.reindex (((η.push u).push a).push B) ghCriticalStart) rfl wb
  have core (a B : N₀.Domain) :=
    (rt_model_delta_l tr ne gh_critical_core_delta
      (Env.reindex (((η.push u).push a).push B) ghCriticalSlot)).trans
        (gh_critical_core_read Z _ ok)
  simp only [ghCriticalStage,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_rename]
  constructor
  · rintro ⟨v,ow,a,B,ba,fr,ext,first⟩
    have eq : v = u := Subtype.ext ((omega v).mp ow)
    subst v
    have root := (front a B).mp fr
    exact ⟨a.val,B.val,⟨(hc _).mp B.property,(base a B).mp ba,root,(tail a B root.2.2.1).mp ext⟩,
      (core a B).mp first⟩
  rintro ⟨a,B,⟨bh,ba,root,ext⟩,first⟩
  let D : N₀.Domain := ⟨B,(hc _).mpr bh⟩
  let d : N₀.Domain := ⟨a,tr B D.property a root.2.1⟩
  exact ⟨u,(omega u).mpr rfl,d,D,(base d D).mpr ba,(front d D).mpr root,
    (tail d D root.2.2.1).mpr ext,(core d D).mpr first⟩

#print axioms gh_critical_stage_closed
#print axioms gh_critical_stage_read
end UltimateL.Intro.RankMarker
