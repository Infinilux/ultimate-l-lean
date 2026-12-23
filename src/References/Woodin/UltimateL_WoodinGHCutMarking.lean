import UltimateL_WoodinGHCutScan

/-! Bounded, single-valued marking works uniformly on all domains in any
lower layer. No smallness of the domain or ambient well-order is needed. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

set_predicate GhCutScan / ghCutScan_m (T F Y) in M :=
  ⟪(∀ p ∈ Y, GhCutPick(T,F,p)) ∧
    ∀ s ∈ T, ∀ D ∈ s, ∀ p ∈ D, GhCutPick(T,F,p) → p ∈ Y⟫

theorem gh_cut_scan_delta {n} (T F Y : Term n) : (ghCutScan_m T F Y).IsDelta0 :=
  .conj (.forallMem _ (gh_cut_pick_delta ..)) (.forallMem _ (.forallMem _
    (.forallMem _ (.imp (gh_cut_pick_delta ..) (.mem _ _)))))

noncomputable def ghCutScanOp : S1_binary 1 := S1_binary.of_delta0 {
  code := closedₛ ghCutScan_m (.bound 2) (.bound 1) .newest
  delta0 := deltaₛ gh_cut_scan_delta .. }

include Z in
theorem gh_cut_scan_read :
    ghCutScanOp.schema.denote (ja_env_l T) F Y ↔
      ∀ p, M.mem p Y ↔ GhCutPick (M:=M) T F p := by
  have eq : ghCutScanOp.schema.denote (ja_env_l T) F Y ↔ GhCutScan (M:=M) T F Y := by
    simp only [ghCutScanOp,S1_binary.of_delta0_sat_l,schema_read,ghCutScan_sat_l Z.1]
    rfl
  rw [eq]
  constructor
  · rintro ⟨left,right⟩ p
    refine ⟨left p,fun h => ?_⟩
    have save := h
    obtain ⟨s,st,D,ds,_,_,_,pd,_⟩ := save
    exact right s st D ds p pd h
  exact fun h => ⟨fun p => (h p).mp,fun _ _ _ _ p _ => (h p).mpr⟩

include Z in
theorem gh_cut_scan_unique (T F V W : M.Domain)
    (v : ghCutScanOp.schema.denote (ja_env_l T) F V)
    (u : ghCutScanOp.schema.denote (ja_env_l T) F W) : V = W :=
  Z.1.eq_of_same_members _ _ fun p => ((gh_cut_scan_read Z).mp v p).trans
    ((gh_cut_scan_read Z).mp u p).symm

include Z in
theorem gh_cut_scan_cert (tc : M.TransitiveSet C) (rc : Rd_closed_d C)
    (bc : M.mem B C) (tb : M.TransitiveSet B) (ub : M.mem T B) (fb : M.mem F B) :
    ∃ Y, Si_cert_d C ghCutScanOp (ja_env_l T) F Y := by
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghCutPick_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_cut_pick_delta .. }
  let ρ : Env M 2 := ⟨fun i => [T,F].get i,fun _ => T⟩
  obtain ⟨Y,yc,read⟩ := rd_bounded_filter_l K rc tc bc tb ψ ρ
    (Fin.cases ⟨tc B bc T ub,tb T ub⟩ (Fin.cases ⟨tc B bc F fb,tb F fb⟩ (fun i => i.elim0)))
  have val p : M.mem p Y ↔ M.mem p B ∧ GhCutPick (M:=M) T F p := by
    rw [read]
    simp only [ψ,schema_eval,ghCutPick_sat_l Z.1]
    rfl
  obtain ⟨W,wc,tw,_,yw⟩ := rd_bounded_enclosed_l K rc bc tb yc (fun t h => ((val t).mp h).1)
  have op : ghCutScanOp.schema.denote (ja_env_l T) F Y := by
    apply (gh_cut_scan_read Z).mpr
    intro p
    refine (val p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨s,st,D,ds,_,_,_,pd,_⟩ := h
    exact tb D (tb s (tb T ub s st) D ds) p pd
  exact ⟨Y,si_delta_l _ (ja_env_l T) ⟨W,wc,tw,yw⟩ ((S1_binary.of_delta0_sat_l ..).mp op)⟩

#print axioms gh_cut_scan_delta
#print axioms gh_cut_scan_read
#print axioms gh_cut_scan_unique
#print axioms gh_cut_scan_cert
end UltimateL.Intro.RankMarker
