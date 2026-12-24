import UltimateL_WoodinGHNormSuccessorDiagonal
import UltimateL_WoodinGHNormMicroTape
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter

/-! Properness of the genuine same-seed finite-fragment collapse when it
preserves a microstep containing the successor's internal real powerset.
No internal Mostowski map is required. The finite fragment need not
preserve the global OD reading; that is a separate obstacle. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
set_option maxHeartbeats 1600000

include Z in
theorem gh_norm_hull_powerset_diagonal {V U R H G P : M.Domain} (tv : M.TransitiveSet V)
    (step : Jh_step_d V U) (ru : M.mem R U) (gu : M.mem G U) (names : GhNormPartialNames (M:=M) R H G)
    (pu : M.mem P U) (power : ∀ Y, M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R)
    (ph : M.MemberSubset P H) : False := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ghNormNamesDiag_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ .neg (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))) }
  let ρ : Env M 2 := ⟨fun i=>[P,G].get i,fun _=>P⟩
  obtain ⟨D,du,dd⟩ := gh_norm_successor_separation Z tv step ru φ ρ
    (Fin.cases pu (Fin.cases gu (fun i=>i.elim0)))
  have law x : M.mem x D ↔ M.mem x R ∧ ¬∃ Y, M.mem Y P ∧ Rd_entry_d x Y G ∧ M.mem x Y := by
    rw [dd x];apply and_congr_right; intro _
    simp only [φ,schema_eval,ghNormNamesDiag_sat_l Z.1];rfl
  have dp := (power D).mpr ⟨du,fun x xd=>((law x).mp xd).1⟩
  have dh := ph D dp
  obtain ⟨q,qr,qd⟩ := names.1 D dh
  have notMem : ¬M.mem q D := fun yes=>((law q).mp yes).2 ⟨D,dp,qd,yes⟩
  apply notMem ((law q).mpr ⟨qr,?_⟩)
  rintro ⟨Y,yp,qy,qY⟩
  exact notMem (names.unique Z qr (ph Y yp) dh qy qd ▸ qY)

include Z in
theorem gh_norm_named_collapse_index_strict {S α V U R H G C F γ V' P X X' : M.Domain}
    (ss : M.TransitiveSet S) (rs : M.mem R S) (all : M.MemberSubset S H)
    (old : Ja_d S α V) (step : Jh_step_d V U) (ru : M.mem R U)
    (gu : M.mem G U) (names : GhNormPartialNames (M:=M) R H G)
    (trC : M.TransitiveSet C) (iso : Mc_iso_d H C F)
    (ax : Rd_entry_d α γ F) (new : Ja_d S γ V')
    (xx : Rd_entry_d X X' F) (xt : M.TransitiveSet X) (pu : M.mem P U) (px : M.mem P X)
    (power : ∀ Y, M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R)
    (same : V'=V → X'=X)
    (subset_up : ∀ y z, Rd_entry_d y z F → M.MemberSubset z R → M.MemberSubset y R) : M.mem γ α := by
  have tv := ja_transitive_l S P₀ ss old.2
  obtain ⟨og,ga⟩ := mc_value_ordinal_bound_l P₀ old.1 (iso.toMc_map_d.canonical_l P₀ trC ax)
  rcases KP.ordinal_trichotomy_l K og old.1 with eq|lt|gt
  · subst γ
    have ve := ja_value_unique_l S P₀ new.2 old.2
    have xe := same ve
    have xC : M.mem X C := xe ▸ (iso.function.bound_l xx).2
    have ph : M.MemberSubset P H := by
      intro y yp
      have yc := trC X xC y (xt P px y yp)
      obtain ⟨a,ay⟩ := iso.onto y yc
      have aR := subset_up a y ay ((power y).mp yp).2
      have aS : M.MemberSubset a S := fun z az=>ss R rs z (aR z az)
      have eq := mc_fixed_subset_l P₀ ss all aS (iso.toMc_map_d.canonical_l P₀ trC ay)
      exact eq ▸ (iso.function.bound_l ay).1
    exact False.elim (gh_norm_hull_powerset_diagonal Z tv step ru gu names pu power ph)
  · exact lt
  · exact False.elim (KP.mem_irrefl_d K α (ga α gt))

include Z in
theorem gh_norm_micro_collapse_index_strict {w e n i S α V U R H G C F γ V' P X X' A Q D' G' W : M.Domain}
    (hw : M.IsOmega w) (ee : ∀ x, ¬M.mem x e) (nw : M.mem n w)
    (ss : M.TransitiveSet S) (rs : M.mem R S) (all : M.MemberSubset S H)
    (old : Ja_d S α V) (step : Jh_step_d V U) (ru : M.mem R U)
    (gu : M.mem G U) (names : GhNormPartialNames (M:=M) R H G)
    (trC : M.TransitiveSet C) (iso : Mc_iso_d H C F)
    (ax : Rd_entry_d α γ F) (new : Ja_d S γ V')
    (xx : Rd_entry_d X X' F) (xt : M.TransitiveSet X) (pu : M.mem P U) (px : M.mem P X)
    (power : ∀ Y, M.mem Y P ↔ M.mem Y U ∧ M.MemberSubset Y R)
    (tower : GhNormMicroTower Z w V U A W Q) (xrow : Rd_entry_d i X Q)
    (tape : GhNormMicroTape (M:=M) e n V' D' G') (newrow : Rd_entry_d i X' G')
    (subset_up : ∀ y z, Rd_entry_d y z F → M.MemberSubset z R → M.MemberSubset y R) : M.mem γ α := by
  apply gh_norm_named_collapse_index_strict Z ss rs all old step ru gu names trC iso ax new xx xt pu px power ?_ subset_up
  intro eq
  subst V'
  exact tower.function.1.2 i X' X (gh_norm_micro_tape_match Z hw ee nw tower tape newrow) xrow


#print axioms gh_norm_hull_powerset_diagonal
#print axioms gh_norm_named_collapse_index_strict
#print axioms gh_norm_micro_collapse_index_strict
end UltimateL.Intro.RankMarker
