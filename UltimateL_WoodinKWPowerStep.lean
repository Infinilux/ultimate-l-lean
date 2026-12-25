import UltimateL_WoodinKWPositive

/-! Make room above any requested lower bound as well as the small
algebra. The internal cardinal is the size of an actual ground power
set. In particular we do not require the exterior's ω₁ to be regular
in the ground, or bounded by any fixed component of the Prikry path. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 520000
open LargeCardinal Pmax

variable {N : Structure.{0}} (C : N.Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
variable (e : FullMap N M) {w Ω : M.Domain} (small : GhKWSmallPowers Z w Ω)
include C

theorem gh_kw_ord_join {a b : N.Domain} (ao : N.IsOrdinal a) (bo : N.IsOrdinal b) :
    ∃ r, (r=a ∨ r=b) ∧ N.MemberSubset a r ∧ N.MemberSubset b r := by
  rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) ao bo with eq|ab|ba
  · subst b
    exact ⟨a,Or.inl rfl,fun _ h => h,fun _ h => h⟩
  · exact ⟨b,Or.inr rfl,bo.transitive a ab,fun _ h => h⟩
  · exact ⟨a,Or.inl rfl,fun _ h => h,ao.transitive b ba⟩

include small

theorem gh_kw_power_step {v a b : N.Domain} (hw : N.IsOmega v) (lo : M.mem (e.map a) Ω)
    (low : M.mem (e.map b) Ω) :
    ∃ κ, N.IsUncountableCardinal I v κ ∧ N.mem a κ ∧ N.mem b κ ∧ M.mem (e.map κ) Ω := by
  have ord {x : N.Domain} (h : M.mem (e.map x) Ω) :=
    (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr (small.one.1.mem h)
  have vw : M.mem (e.map v) Ω := by
    rw [(image_omega_kp_l e.map e.inj e.full W K hw).eq_l Z.1 small.nat]
    exact (small.one.2 w (small.nat.isOrdinal K)).mpr (ZF.exists_inclusionInjection Z J (fun _ h => h))
  obtain ⟨r,choice,ar,br⟩ := gh_kw_ord_join C (ord lo) (ord low)
  have lr : M.mem (e.map r) Ω := choice.elim (fun eq => eq.symm ▸ lo) (fun eq => eq.symm ▸ low)
  obtain ⟨s,which,rs,vs⟩ := gh_kw_ord_join C (ord lr) (ord vw)
  have ls : M.mem (e.map s) Ω := which.elim (fun eq => eq.symm ▸ lr) (fun eq => eq.symm ▸ vw)
  obtain ⟨P,pow,cantor⟩ := ZF.exists_powerSet_cardinalLess W I s
  obtain ⟨κ,card⟩ := ZFC.cardinal_rep_l I C P
  have sz := (small.one.2 (e.map s) (small.one.1.mem ls)).mp ls
  have lt := (gh_kw_full_family Z C e small (B:=P) (fun z => (pow z).mp) sz).2 κ card
  have dominates {x} (ox : N.IsOrdinal x) (xs : N.MemberSubset x s) : N.mem x κ := by
    have no (ks : N.MemberSubset κ s) : False := by
      obtain ⟨g,gi⟩ := card.2.symm W I
      obtain ⟨u,ui⟩ := ZF.exists_inclusionInjection W I ks
      exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual W I cantor.1
        (ZF.exists_compositionInjection W I gi.1 ui))
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) ox card.1.1 with eq|xk|kx
    · exact (no (eq ▸ xs)).elim
    · exact xk
    · exact (no (fun y hy => xs y (ox.transitive κ kx y hy))).elim
  exact ⟨κ,⟨card.1,dominates (ord vw) vs⟩,dominates (ord lo) (fun y hy => rs y (ar y hy)),
    dominates (ord low) (fun y hy => rs y (br y hy)),lt⟩

#print axioms gh_kw_power_step
end UltimateL.Intro.RankMarker
