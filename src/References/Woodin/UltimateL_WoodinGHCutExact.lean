import UltimateL_WoodinGHCutOrder

/-! The newly marked sets are exactly the fibers of the old collapse. The
minimal counterexample test is formed by Separation in the ambient model. -/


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

variable {D R H i G p : M.Domain} (collapse : M.IsWellOrderCollapseFunction J H R X D)
    (range : M.IsRangeOf J a H) (oa : M.IsOrdinal a)

include Z collapse range oa in
set_option maxHeartbeats 1400000 in
theorem gh_cut_scan_exact (pack : KPair_d M T D R) (fn : Fn0_d a B F)
    (steps : ∀ j, M.mem j a → ∀ Y, Rd_entry_d j Y F →
      ∃ G, M.IsRestrictionOf J G F j ∧ ghCutScanOp.schema.denote (ja_env_l T) G Y) :
    ∀ i, M.mem i a → ∀ Y, Rd_entry_d i Y F →
      ∀ p, M.mem p D → (M.mem p Y ↔ Rd_entry_d p i H) := by
  obtainₛ Q,bad := ⟪i ∈ a | ¬ ∀ Y ∈ B, rd_entry0_sat_l(i,Y,F) →
    ∀ p ∈ D, p ∈ Y ↔ rd_entry0_sat_l(p,i,H)⟫
  intro i ia Y iy p pd
  apply Classical.byContradiction
  intro no
  have iq := (bad i).mpr ⟨ia,fun k => no (k Y (fn.bound_l iy).2 iy p pd)⟩
  obtain ⟨j,jq,min⟩ := KP.mem_minimal_exists_d K ⟨i,iq⟩
  obtain ⟨ja,fail⟩ := (bad j).mp jq
  apply fail
  intro V _ jv x xd
  obtain ⟨G,cut,op⟩ := steps j ja V jv
  have old (l) (lj : M.mem l j) (W) (lw : Rd_entry_d l W F) (r) (rd : M.mem r D) :
      M.mem r W ↔ Rd_entry_d r l H :=
    Classical.byContradiction fun h => min l ((bad l).mpr
      ⟨oa.transitive _ ja _ lj,fun k => h (k W (fn.bound_l lw).2 lw r rd)⟩) lj
  exact ((gh_cut_scan_read Z).mp op x).trans ((gh_cut_pick pack).trans
    ((and_iff_right xd).trans (gh_cut_mark_iff Z collapse range oa ja xd
      (gh_cut_scan_prior Z oa ja fn cut old))))

set_predicate GhCutFiber / ghCutFiber_m (D a B F r) in M :=
  ⟪∃ p ∈ D, ∃ i ∈ a, kpair0_sat_l(r,p,i) ∧
    ∃ V ∈ B, rd_entry0_sat_l(i,V,F) ∧ p ∈ V⟫

theorem gh_cut_fiber_delta {n} (D a B F r : Term n) : (ghCutFiber_m D a B F r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem _ _)))))

include Z collapse range in
theorem gh_cut_fiber (fn : Fn0_d a B F)
    (law : ∀ i, M.mem i a → ∀ V, Rd_entry_d i V F →
      ∀ p, M.mem p D → (M.mem p V ↔ Rd_entry_d p i H))
    {P : M.Domain} (prod : M.IsCartesianProduct J P D a) (r : M.Domain) :
    M.mem r H ↔ M.mem r P ∧ GhCutFiber (M:=M) D a B F r := by
  constructor
  · intro rh
    obtain ⟨p,i,hp⟩ := collapse.1.1 r rh
    have pi : Rd_entry_d p i H := ⟨r,hp,rh⟩
    have ia := (range i).mpr ⟨p,pi⟩
    have pd := (collapse.2.1 p).mpr ⟨i,pi⟩
    obtain ⟨V,vb,iv⟩ := fn.2.1 i ia
    exact ⟨(prod r).mpr ⟨p,pd,i,ia,hp⟩,p,pd,i,ia,hp,V,vb,iv,(law i ia V iv p pd).mpr pi⟩
  rintro ⟨_,p,pd,i,ia,hp,V,_,iv,pv⟩
  obtain ⟨s,pair,sh⟩ := (law i ia V iv p pd).mp pv
  exact kpair_unique_l M Z.1 pair hp ▸ sh

#print axioms gh_cut_scan_exact
#print axioms gh_cut_fiber_delta
#print axioms gh_cut_fiber
end UltimateL.Intro.RankMarker
