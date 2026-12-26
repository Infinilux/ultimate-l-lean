import UltimateL_WoodinGHNormPredecessorNames
import UltimateL_WoodinGHNormOrdinalNameChart
import UltimateL_WoodinGHLocalSkolemPick

/-! Transfer the genuine ordinal-word/real name chart on the predecessor
to *any* specified enclosing object of its successor, without a real
enumeration of ordinals, or a chart of the entire successor. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 850000

private set_predicate EncloseRow / encloseRow_m (V A Q C F b) in M :=
  ⟪∃ q ∈ Q, ∃ a ∈ A, kpair0_sat_l(b,q,a) ∧
    ∃ v ∈ V, rd_entry0_sat_l(q,v,C) ∧ rd_entry0_sat_l(v,a,F)⟫

include Z in
theorem gh_norm_enclosure_chart {w R V U A W Q C : M.Domain} (hw : M.IsOmega w)
    (tv : M.TransitiveSet V) (rud : Rd_closed_d V) (wv : M.MemberSubset w V) (wu : M.mem w U)
    (step : Jh_step_d V U) (au : M.mem A U) (qu : M.mem Q U) (prod : M.IsCartesianProduct J Q W R)
    (cu : M.mem C U)
    (covers : ∀ y, M.mem y V → ∃ p r, M.mem p W ∧ M.mem r R ∧ GhLocalNameVal C p r y)
    (single : ∀ p r y z, GhLocalNameVal C p r y → GhLocalNameVal C p r z → y=z) :
    ∃ G, M.mem G U ∧ (∀ a, M.mem a A → ∃ p r, M.mem p W ∧ M.mem r R ∧ GhBoundedNameVal Q G p r a) ∧
      ∀ p r a b, GhBoundedNameVal Q G p r a → GhBoundedNameVal Q G p r b → a=b := by
  obtain ⟨F,fu,nm⟩ := gh_norm_successor_predecessor_names Z hw tv rud wv wu step au
  have vu := (jh_step_spec_l K₁ step).2.2
  obtain ⟨B,bu,box⟩ := gh_club_product Z (jh_step_spec_l K₁ step).1 qu au
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ encloseRow_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .existsMem _ <| .existsMem _ <| .conj (kpair0_delta_l ..) <| .existsMem _ <|
      .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..) }
  let ρ : Env M 5 := ⟨fun i=>[V,A,Q,C,F].get i,fun _=>V⟩
  obtain ⟨G,gu,cuts⟩ := gh_norm_successor_separation Z tv step bu φ ρ
    (Fin.cases vu (Fin.cases au (Fin.cases qu (Fin.cases cu (Fin.cases fu (fun i=>i.elim0))))))
  have cut b : M.mem b G ↔ M.mem b B ∧ EncloseRow (M:=M) V A Q C F b := by
    rw [cuts];simp only [φ,schema_eval,encloseRow_sat_l Z.1];rfl
  have read q a : Rd_entry_d q a G ↔ M.mem q Q ∧ M.mem a A ∧
      ∃ v, M.mem v V ∧ Rd_entry_d q v C ∧ Rd_entry_d v a F := by
    constructor
    · rintro ⟨b,pc,bg⟩
      obtain ⟨_,q',qq,a',aa,pc',v,vv,qv,va⟩ := (cut b).mp bg
      obtain ⟨rfl,rfl⟩ := J.injective pc pc'
      exact ⟨qq,aa,v,vv,qv,va⟩
    · rintro ⟨qq,aa,v,vv,qv,va⟩
      obtain ⟨b,pc⟩ := J.total q a
      exact ⟨b,pc,(cut b).mpr ⟨(box b).mpr ⟨q,qq,a,aa,pc⟩,q,qq,a,aa,pc,v,vv,qv,va⟩⟩
  refine ⟨G,gu,?_,?_⟩
  · intro a aa
    obtain ⟨v,vv,va⟩ := nm.1 a aa
    obtain ⟨p,r,pw,rr,q,pr,qv⟩ := covers v vv
    have qq := (prod q).mpr ⟨p,pw,r,rr,pr⟩
    exact ⟨p,r,pw,rr,q,qq,pr,(read q a).mpr ⟨qq,aa,v,vv,qv,va⟩⟩
  · rintro p r a b ⟨q,_,pr,qa⟩ ⟨q',_,pr',qb⟩
    obtain rfl := J.unique pr pr'
    obtain ⟨_,aa,v,vv,qv,va⟩ := (read q a).mp qa
    obtain ⟨_,ba,z,_,qz,zb⟩ := (read q b).mp qb
    obtain rfl := single p r v z ⟨q,pr,qv⟩ ⟨q,pr,qz⟩
    exact nm.unique Z vv aa ba va zb

#print axioms gh_norm_enclosure_chart
end UltimateL.Intro.RankMarker
