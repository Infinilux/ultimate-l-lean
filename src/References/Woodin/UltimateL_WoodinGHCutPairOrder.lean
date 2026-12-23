import UltimateL_WoodinGHCutGrid

/-! Recover the actual canonical ordinal pair order and predecessor
domain by two bounded separations. -/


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

variable {U : M.Domain} (hw : M.IsOmega w) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (tr : M.TransitiveSet S)
    (ju : Ja_d (M:=M) S κ U)

variable {D R t p c : M.Domain}

set_predicate GhCutGridEdge / ghCutGridEdge_m (t X r) in M :=
  ⟪∃ p ∈ X, ∃ q ∈ X, kpair0_sat_l(r,p,q) ∧ Oc_less_d(t,p,q)⟫

theorem gh_cut_grid_edge_delta {n} (t X r : Term n) : (ghCutGridEdge_m t X r).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (oc_less_delta_l ..)))

include Z in
theorem gh_cut_grid_edge (order : M.IsCanonicalOrdinalPairOrder J R X t)
    (r : M.Domain) : M.mem r R ↔ GhCutGridEdge (M:=M) t X r := by
  have grid := (oc_grid_read_l Z.1 (KP.exists_pair K)).mpr order.1
  constructor
  · intro h
    obtain ⟨p,q,pq⟩ := order.2.1.1 r h
    obtain ⟨px,qx,lt⟩ := (order.2.2 p q).mp ⟨r,pq,h⟩
    exact ⟨p,px,q,qx,pq,(oc_less_read_l Z.1 (KP.exists_pair K) grid px qx).mpr lt⟩
  rintro ⟨p,px,q,qx,pq,lt⟩
  obtain ⟨s,eq,hs⟩ := (order.2.2 p q).mpr
    ⟨px,qx,(oc_less_read_l Z.1 (KP.exists_pair K) grid px qx).mp lt⟩
  exact kpair_unique_l M Z.1 eq pq ▸ hs

include reg tr ju in
theorem gh_cut_order_mem (tu : M.mem t U) (xu : M.mem X U)
    (order : M.IsCanonicalOrdinalPairOrder J R X t) : M.mem R U := by
  obtain ⟨P,pu,prod⟩ := gh_club_product Z (plain_jensen_limit_rud Z reg.isLimitOrdinal ju) xu xu
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ ghCutGridEdge_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ gh_cut_grid_edge_delta .. }
  let ρ : Env M 2 := ⟨fun i => [t,X].get i,fun _ => X⟩
  obtain ⟨H,hu,cut⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal tr ju pu ψ ρ
    (Fin.cases tu (Fin.cases xu (fun i => i.elim0)))
  have eq : H = R := by
    apply Z.1.eq_of_same_members
    intro r
    rw [cut,gh_cut_grid_edge Z order]
    have test : ψ.toUnarySchema.denote ρ r ↔ GhCutGridEdge (M:=M) t X r := by
      simp only [ψ,schema_eval,ghCutGridEdge_sat_l Z.1]
      rfl
    rw [test]
    refine ⟨And.right,fun h => ⟨?_,h⟩⟩
    obtain ⟨p,px,q,qx,pair,_⟩ := h
    exact (prod r).mpr ⟨p,px,q,qx,pair⟩
  exact eq ▸ hu

include reg tr ju in
theorem gh_cut_pred_mem (pu : M.mem p U) (xu : M.mem X U) (ru : M.mem R U)
    (pred : M.IsPredecessorSet J D R X p) : M.mem D U := by
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨fun i => [p,R].get i,fun _ => R⟩
  obtain ⟨H,hu,cut⟩ := plain_jensen_limit_separation Z reg.isLimitOrdinal tr ju xu ψ ρ
    (Fin.cases pu (Fin.cases ru (fun i => i.elim0)))
  have eq : H = D := by
    apply Z.1.eq_of_same_members
    intro q
    rw [cut,pred]
    simp only [ψ,schema_eval,rd_entry0_sat_l Z.1]
    rfl
  exact eq ▸ hu

#print axioms gh_cut_grid_edge_delta
#print axioms gh_cut_grid_edge
#print axioms gh_cut_order_mem
#print axioms gh_cut_pred_mem
end UltimateL.Intro.RankMarker
