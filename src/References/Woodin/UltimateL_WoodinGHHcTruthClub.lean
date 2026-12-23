import UltimateL_WoodinGHHcTruthRoot

/-! A single compiled decoder succeeds on a club of genuinely
countable Jensen levels, with the same countable ordinal throughout. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
open Pmax
local_alias "P₀" => ZF.models_kpi_l Z
variable {S κ C T b w D H R U V L P p q i x A d : M.Domain}
variable (dc : Dc_d J w) (real : Baire_d J w R)
variable (φ : Kh_form_m 2)
local_alias "Test" => ghHcCompiled φ

variable (xr : M.mem x R) (oq : M.IsOrdinal q) (sq : M.CardinalLessOrEqual J q w)

variable (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)

include real dc xr oq sq ar seed in
set_option maxHeartbeats 2100000 in
theorem gh_hc_truth_club (hart : M.IsHartogsNumber J κ w)
    (defn : GhHcDefines (M:=M) φ w R q x) :
    ∃ H, Oc_club_d κ H ∧ ∀ b, M.mem b H → ∀ T, Ja_d (M:=M) S b T →
      M.TransitiveSet T ∧ (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      M.mem q T ∧ GhNativeRootDecoder (M:=M) T x (ghHcDecode Test) := by
  have wk := gh_hull_omega_lt Z real.1 hart
  have reg := gh_hull_omega_regular Z real.1 dc hart
  have qh := gh_counted_subset Z real.1 oq.transitive sq (show M.MemberSubset q q from fun _ => id)
  obtain ⟨D,dh,cert⟩ := gh_hc_cert_build Z dc real φ (fun _ => id) xr qh ((defn x xr).mpr rfl)
  obtain ⟨P,ph,pack⟩ := gh_hc_family Z real.1 (fun i : Fin 3 => [D,w,q].get i)
    (Fin.cases dh (Fin.cases (gh_counted_omega_reals Z real.1).1 (Fin.cases qh (fun i => i.elim0))))
  obtain ⟨U,lev⟩ := ja_value_exists_l S P₀ κ
  have ju : Ja_d (M:=M) S κ U := ⟨hart.1,lev⟩
  have pu := gh_hc_cut Z real wk reg seed ju ph
  obtain ⟨d,dk,V,jv,pv⟩ := (ja_limit_l S P₀ reg.isLimitOrdinal lev P).mp pu
  obtain ⟨C,club,read⟩ := gh_club_ready Z real wk reg ar seed
  obtain ⟨L,pc,tail⟩ := oc_tail_club_l K reg.isLimitOrdinal dk
  obtain ⟨H,hc,test⟩ := oc_inter_club_l J Z real.1 wk reg club pc
  refine ⟨H,hc,fun b bh T jt => ?_⟩
  obtain ⟨bc,bl⟩ := (test b).mp bh
  obtain ⟨tt,_,st,ready⟩ := (read b bc).2.2 T jt.2
  have db := ((tail b).mp bl).2
  have pt := ja_mono_l S P₀ (jt.1.transitive.memberSubset db) jv jt.2 P pv
  have rt : M.mem R T := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tt S st R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl)))
  have qt := tt P pt q (pack 2)
  exact ⟨tt,⟨st,ready⟩,qt,gh_hc_truth_root Z dc real φ xr oq tt
    (tt P pt w (pack 1)) rt qt (tt P pt D (pack 0)) cert defn⟩

#print axioms gh_hc_truth_club
end UltimateL.Intro.RankMarker
