import UltimateL_WoodinGHCutSupport
import UltimateL_WoodinGHCutSpaceDerivation

/-! Relativization of the actual two-variable decoder. The free parameter
and candidate keep the ordering used by the native root test. -/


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

variable {A R : M.Domain} (real : Baire_d J w R) (wk : M.mem w κ)
    (reg : M.IsRegularCardinal J κ) (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)


variable {U : M.Domain} (ju : Ja_d (M:=M) S κ U)

open Pmax
variable {G H i j t v n r s x e p q z α E : M.Domain}

noncomputable def ghCutRead : BinarySchema 1 :=
  ⟨closedₛ[lr_rel_closed_l _ decode_closed _ _ rfl (fun _ => rfl)]
    lr_rel_m decode .newest (fun i => .bound i.succ)⟩

set_predicate GhCutDecodes / ghCutDecodes_m (T q x) in M :=
  ⟪q ∈ T ∧ x ∈ T ∧ binary_pred_anchor_l[ghCutRead] (constₛ(1,q), x, T, q)⟫

set_option maxHeartbeats 1500000 in
theorem gh_cut_decodes (tr : M.TransitiveSet T) :
    GhCutDecodes (M:=M) T q x ↔ GhFixedHit (M:=M) T q x := by
  have read (qt : M.mem q T) (xt : M.mem x T) :=
    let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
    let η : Env (rt_model_l T n) 2 := ⟨Fin.cases ⟨x,xt⟩ (fun _ => ⟨q,qt⟩),fun _ => ⟨q,qt⟩⟩
    let ρ : Env M 1 := ⟨fun _ => q,fun _ => q⟩
    sc_relative_sat_l tr n decode decode_closed η ((ρ.push x).push T)
      .newest (fun i => .bound i.succ) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  simp only [GhCutDecodes,ghCutRead,schema_eval]
  constructor
  · rintro ⟨qt,xt,hit⟩
    exact ⟨qt,xt,(read qt xt).mp hit⟩
  rintro ⟨qt,xt,hit⟩
  exact ⟨qt,xt,(read qt xt).mpr hit⟩

set_option maxHeartbeats 2400000 in
set_predicate GhCutBound / ghCutBound_m (Y U w q) in M using J, Z.1, K :=
  ⟪∃ α z p t X E, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ X ∈ Y ∧
    GhCutRankAt(Y,α,X) ∧ (E ∈ Y ∧ (∀ f ∈ Y, f ∈ E ↔ Formula.satisfies_isFunctionFromTo_iff(f,w,X))) ∧ E ∈ U⟫

theorem gh_cut_bound : GhCutBound Z Y U w q ↔ GhCutSupport Z Y U w q := by
  constructor
  · rintro ⟨α,z,p,t,X,E,h,k,xy,⟨D,dy,F,fy,cert⟩,assign,eu⟩
    exact ⟨α,z,p,t,X,E,h,k,xy,⟨D,F,dy,fy,cert⟩,assign,eu⟩
  rintro ⟨α,z,p,t,X,E,h,k,xy,⟨D,F,dy,fy,cert⟩,assign,eu⟩
  exact ⟨α,z,p,t,X,E,h,k,xy,⟨D,dy,F,fy,cert⟩,assign,eu⟩

#print axioms gh_cut_decodes
#print axioms gh_cut_bound
end UltimateL.Intro.RankMarker
