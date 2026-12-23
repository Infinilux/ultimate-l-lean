import UltimateL_WoodinGHCriticalFirst

/-! One countable challenge forces every further reply to have the same critical point. -/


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

variable (tb : M.TransitiveSet B) (wb : M.mem w B)
variable (first : GhCriticalFirst Z C w κ)

include hw map tt in
set_option maxHeartbeats 2200000 in
theorem gh_critical_pull (ii : Rd_entry_d i i f) (ww : Rd_entry_d w w f)
    (et : M.mem e T) (inj : M.IsSetInjectionFromTo J e i w) :
    ∃ d, M.mem d C ∧ M.IsSetInjectionFromTo J d i w := by
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := map.2.2.2.2
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => w),fun _ => w⟩
  let ψ : Formula 1 3 := co_inj0_m (.bound 1) (.bound 2) .newest
  have law := emb.exists_delta_l Z hw map.1 tt mc mt ψ
    (co_inj0_m_freeClosed _ _ _ rfl rfl rfl) (co_inj0_delta_l ..) ρ ρ
    (Fin.cases ii (fun _ => ww))
  have read d : Formula.satisfies (ρ.push d) ψ ↔ M.IsSetInjectionFromTo J d i w :=
    (co_inj0_sat_l Z.1 (ρ.push d) (.bound 1) (.bound 2) .newest).trans (co_inj0_iff_l K)
  obtain ⟨d,dc',yes⟩ := law.mpr ⟨e,et,(read e).mpr inj⟩
  exact ⟨d,dc',(read d).mp yes⟩

include hw map tt tb wb first in
set_option maxHeartbeats 3200000 in
theorem gh_critical_stable (et : M.mem e T) (inj : M.IsSetInjectionFromTo J e κ w) :
    GhCriticalPoint (M:=M) f κ := by
  obtain ⟨_,_,_,_,mc,mt,emb⟩ := map.2.2.2.2
  obtain ⟨κ',_,kk⟩ := emb.1.1.2.2 κ first.1
  have ww := map.2.2.2.1 w wb
  have ok := first.2.1
  have ok' := emb.ordinal_l Z hw map.1 tt mc mt kk ok
  have lt : M.mem κ κ' := by
    rcases KP.ordinal_trichotomy_l K ok ok' with eq|up|down
    · subst κ'
      obtain ⟨d,dc',di⟩ := gh_critical_pull Z hw map tt kk ww et inj
      exact (first.2.2.1 d dc' di).elim
    · exact up
    exact (KP.mem_irrefl_d K κ' (gh_moving_bound Z hw map tt ok kk κ' down)).elim
  obtain ⟨τ,low,point⟩ := gh_critical_point Z hw map tt ok kk lt
  rcases low with rfl|tk
  · exact point
  obtain ⟨a,ac,ai⟩ := first.2.2.2 τ tk
  obtain ⟨τ',ff,hit⟩ := point.2.1
  obtain ⟨z,zt,entry⟩ := gh_step_onto Z hw map tt ff ww
    (fun i iw => map.2.2.2.1 i (tb w wb i iw)) ac ai τ hit
  exact (KP.mem_irrefl_d K τ ((emb.1.1.1.2 z z τ (point.2.2 z zt) entry) ▸ zt)).elim

include hw first in
theorem gh_critical_challenge (tc : M.TransitiveSet C) (small : M.CardinalLessOrEqual J C w)
    (wc : M.mem w C) :
    ∃ e, Kh_counted_d w e ∧ M.IsSetInjectionFromTo J e κ w := by
  have kh := gh_counted_subset Z hw tc small (tc κ first.1)
  obtain ⟨e,inj⟩ := gh_thin_small Z hw kh
  exact ⟨e,gh_echo_graph Z hw tc small (tc κ first.1) (inj.1.mono_target_l J (tc w wc)),inj⟩

#print axioms gh_critical_pull
#print axioms gh_critical_stable
#print axioms gh_critical_challenge
end UltimateL.Intro.RankMarker
