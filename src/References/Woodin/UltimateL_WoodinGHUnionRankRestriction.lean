import UltimateL_WoodinGHUnionSeedHOD

/-! Compare cumulative ranks only on a common transitive set. Both histories can be internal to nonstandard models and need not give the same powersets. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}


set_predicate GhUnionRankLocal / ghUnionRankLocal_m (X α F G i) in M using Z.1 :=
  ⟪i ∈ α → ∀ A D, rd_entry0_sat_l(i,A,F) → rd_entry0_sat_l(i,D,G) →
      ∀ t ∈ X, t ∈ A ↔ t ∈ D⟫

theorem gh_union_local_step
    (tr : M.TransitiveSet X) (fn : Fn0_d α B F) (gn : Fn0_d α C G)
    (sub : M.MemberSubset β α)
    (left : ∀ t, M.mem t X → Vc_step_d β B F U t)
    (right : ∀ t, M.mem t X → Vc_step_d β C G V t)
    (prev : ∀ i, M.mem i β → ∀ A D, Rd_entry_d i A F → Rd_entry_d i D G →
      ∀ t, M.mem t X → (M.mem t A ↔ M.mem t D)) :
    ∀ t, M.mem t X → (M.mem t U ↔ M.mem t V) := by
  intro t tx
  constructor
  · intro tu
    obtain ⟨i,ib,A,_,fa,ta⟩ := (left t tx).mp tu
    obtain ⟨D,dc',gd⟩ := gn.2.1 i (sub i ib)
    exact (right t tx).mpr ⟨i,ib,D,dc',gd,fun z zt =>
      (prev i ib A D fa gd z (tr t tx z zt)).mp (ta z zt)⟩
  intro tv
  obtain ⟨i,ib,D,_,gd,td⟩ := (right t tx).mp tv
  obtain ⟨A,ab,fa⟩ := fn.2.1 i (sub i ib)
  exact (left t tx).mpr ⟨i,ib,A,ab,fa,fun z zt =>
    (prev i ib A D fa gd z (tr t tx z zt)).mpr (td z zt)⟩

include Z in
set_option maxHeartbeats 3000000 in
theorem gh_union_local_rank
    (tr : M.TransitiveSet X) (xX : M.mem x X)
    (left : ∀ t, M.mem t X → Vc_d α U B F t)
    (right : ∀ t, M.mem t X → Vc_d α V C G t) : M.mem x U ↔ M.mem x V := by
  have oa := (left x xX).1
  have fn := (left x xX).2.1
  have gn := (right x xX).2.1
  let ρ : Env M 4 := ⟨fun j => [X,α,F,G].get j,fun _ => X⟩
  let φ : UnarySchema 4 := ⟨closedₛ ghUnionRankLocal_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest⟩
  have sat i : φ.denote ρ i ↔ GhUnionRankLocal (M:=M) X α F G i := by
    simp only [φ,schema_eval,ghUnionRankLocal_sat_l Z]
    rfl
  refine gh_union_local_step tr fn gn (β:=α) (fun _ => id)
    (fun t ht => (left t ht).2.2.2) (fun t ht => (right t ht).2.2.2) ?_ x xX
  intro i hi
  apply (sat i).mp (ZF.mem_ind_l M Z J φ ρ ?_ i) hi
  intro j ih
  apply (sat j).mpr
  intro ja A D fa gd
  exact gh_union_local_step tr fn gn (oa.transitive j ja)
    (fun t ht => (left t ht).2.2.1 j ja A (fn.bound_l fa).2 fa)
    (fun t ht => (right t ht).2.2.1 j ja D (gn.bound_l gd).2 gd)
    (fun k kj => (sat k).mp (ih k kj) (oa.transitive j ja k kj))

#print axioms gh_union_local_step
#print axioms gh_union_local_rank
end UltimateL.Intro.RankMarker
