import UltimateL_WoodinGHShortLimit

/-! The actual decoder relative to the cut and the two ways a larger
relative rank can be captured, with all quantifiers in the set language. -/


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

variable {D m k c u y l : M.Domain}

noncomputable def ghShortRead : BinarySchema 1 :=
  ⟨closedₛ[lr_rel_closed_l _ gh_short_closed _ _ rfl (fun _ => rfl)]
    lr_rel_m ghShortDecode .newest (fun i => .bound i.succ)⟩

set_predicate GhShortDecodes / ghShortDecodes_m (T q x) in M :=
  ⟪q ∈ T ∧ x ∈ T ∧ binary_pred_anchor_l[ghShortRead] (constₛ(1,q), x, T, q)⟫

set_option maxHeartbeats 1500000 in
theorem gh_short_decodes (tr : M.TransitiveSet T) :
    GhShortDecodes (M:=M) T q x ↔ GhShortHit (M:=M) T q x := by
  have read (qt : M.mem q T) (xt : M.mem x T) :=
    let n : Nonempty {y // M.mem y T} := ⟨⟨x,xt⟩⟩
    let η : Env (rt_model_l T n) 2 := ⟨Fin.cases ⟨x,xt⟩ (fun _ => ⟨q,qt⟩),fun _ => ⟨q,qt⟩⟩
    let ρ : Env M 1 := ⟨fun _ => q,fun _ => q⟩
    sc_relative_sat_l tr n ghShortDecode gh_short_closed η ((ρ.push x).push T)
      .newest (fun i => .bound i.succ) rfl
      (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  simp only [GhShortDecodes,ghShortRead,schema_eval]
  constructor
  · rintro ⟨qt,xt,hit⟩
    exact ⟨qt,xt,(read qt xt).mp hit⟩
  rintro ⟨qt,xt,hit⟩
  exact ⟨qt,xt,(read qt xt).mpr hit⟩

set_option maxHeartbeats 2100000 in
set_predicate GhShortBound / ghShortBound_m (Y U κ q) in M using J, Z.1, K :=
  ⟪∃ α z p t X, oc_pair_sat_l(α,z,t) ∧ oc_pair_sat_l(t,p,q) ∧ X ∈ Y ∧ GhCutRankAt(Y,α,X) ∧
    ((∃ B ∈ U, X ⊆ B) ∨ (α ∈ κ ∧ Formula.satisfies_isLimitOrdinal_iff(α) ∧ X ⊆ U))⟫

include real wk reg ar seed ju in
theorem gh_short_bound (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)
    (frame : GhCutFrame Z Y w q x α X E) : GhShortBound Z Y U κ q ↔ M.mem X U := by
  obtain ⟨z,p,t,_,_,_,_,_,xy,_,_,_,h,k,rank,_⟩ := frame
  have pair := gh_pair_cert_ambient Z h
  have code := gh_pair_cert_ambient Z k
  constructor
  · rintro ⟨b,_,_,v,V,h',k',vy,⟨D,dy,F,fy,cert⟩,small⟩
    have et := (oc_pair_injective_l J Z code k').1
    subst v
    have ea := (oc_pair_injective_l J Z pair h').1
    subst b
    have same : X = V := rank.unique_l Z ty xy vy ⟨D,F,dy,fy,cert⟩
    subst V
    rcases small with ⟨B,bu,xb⟩|⟨ak,lim,xu⟩
    · exact (gh_rank_from_cover Z real wk reg ar seed ju ty uy xy rank bu xb).2
    exact gh_limit_rank_at_cut Z real wk reg ar seed ju ty uy xy rank lim ak xu
  intro xu
  obtain ⟨D,F,dy,fy,cert⟩ := rank
  exact ⟨α,z,p,t,X,pair,code,xy,⟨D,dy,F,fy,cert⟩,.inl ⟨X,xu,fun _ => id⟩⟩

#print axioms gh_short_decodes
#print axioms gh_short_bound
end UltimateL.Intro.RankMarker
