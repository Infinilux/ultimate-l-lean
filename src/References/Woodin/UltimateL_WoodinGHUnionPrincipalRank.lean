import UltimateL_WoodinGHUnionSeedRankLaw
import UltimateL_WoodinGHSteelTrangOldThreshold

/-! Identify the principal rank as the supremum of all strictly smaller seed Thetas. This compares the fixed marked witness in arbitrary seed models, including pointclass seeds. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable {N O ρ σ τ V' T' P' L' i' j' : M.Domain}

variable (rw : RankedWadge (D:=M) w R Q α G)
variable (semi : UnaryWadgeSemilinearity (D:=M) w R)

variable (gap : GhIndexedGap Z w R θ I x f g)
    (point : GhPrincipalPoint Z R θ I x A S) (ha : ThetaAt Z point.2.1 η)
    (ra : Rd_entry_d A ρ G) (t : Seed (M:=M) B R T) (ht : ThetaAt Z t β)

include rw gap point ra t ht in
theorem gh_union_marked_rank_iff :
    GhInternalMarkedWitness Z t x f g ↔ M.mem ρ β :=
  (gh_old_marked_iff_principal_mem Z gap point t).trans
    (gh_union_seed_rank_iff Z gap.real rw (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) t ht ra)

include rw gap point ha ra in
theorem gh_union_principal_inside : M.mem ρ η :=
  (gh_union_seed_rank_iff Z gap.real rw (unary_wadge_semilinearity_of_ad Z gap.real gap.ad)
    point.2.1 ha ra).mp (point.2.1.contains_left Z)

include rw gap point ha ra t ht in
theorem gh_union_principal_step : M.mem ρ β ↔ M.MemberSubset η β := by
  refine ⟨fun lt => ?_,fun h => h _ (gh_union_principal_inside Z rw gap point ha ra)⟩
  exact theta_mono Z t point.2.1 ht ha
    ((gh_union_seed_rank_iff Z gap.real rw (unary_wadge_semilinearity_of_ad Z gap.real gap.ad)
      t ht ra).mpr lt)

include rw gap point ha ra t ht in
theorem gh_union_below_principal : M.mem β η ↔ M.MemberSubset β ρ := by
  have step := gh_union_principal_step Z rw gap point ha ra t ht
  have re := gh_union_principal_inside Z rw gap point ha ra
  have oe := gh_seed_theta_ordinal Z point.2.1 ha
  have ob := gh_seed_theta_ordinal Z t ht
  constructor
  · intro be
    rcases KP.ordinal_trichotomy_l K ob (oe.mem re) with eq|lt|gt
    · exact eq ▸ fun _ => id
    · exact (oe.mem re).transitive.memberSubset lt
    exact (KP.mem_irrefl_d K β (step.mp gt _ be)).elim
  intro le
  rcases KP.ordinal_trichotomy_l K ob (oe.mem re) with eq|lt|gt
  · exact eq.symm ▸ re
  · exact oe.transitive _ re _ lt
  exact (KP.mem_irrefl_d K ρ (le _ gt)).elim

include rw gap point ha ra in
set_option maxHeartbeats 2600000 in
theorem gh_union_principal_supremum :
    ∀ i, M.mem i ρ ↔ ∃ B T, M.MemberSubset B R ∧
      ∃ t : Seed (M:=M) B R T, ∃ β, ThetaAt Z t β ∧ M.mem β η ∧ M.mem i β := by
  intro i
  constructor
  · intro ir
    obtain ⟨aq,rα⟩ := rw.2.2.1.bound_l ra
    have iα := rw.2.1.transitive _ rα _ ir
    obtain ⟨B,bq,bi⟩ := rw.2.2.2.1 _ iα
    have br := (rw.1 _).mp bq
    obtain ⟨T,t⟩ := seed_exists Z B R
    obtain ⟨b,hb⟩ := theta_exists (la_model_zf_l T Z t.transitive) (t.real Z)
    have ht : ThetaAt Z t b.val := ⟨b,rfl,hb⟩
    have less := (rw.2.2.2.2 B bq A aq i iα ρ rα bi ra).mpr ir
    have be := (gh_seed_theta_below_iff Z gap point ha br t ht).mpr less
    have ib := (gh_union_seed_rank_iff Z gap.real rw (unary_wadge_semilinearity_of_ad Z gap.real gap.ad)
      t ht bi).mp (t.contains_left Z)
    exact ⟨B,T,br,t,b.val,ht,be,ib⟩
  rintro ⟨B,T,_,t,β,ht,be,ib⟩
  exact (gh_union_below_principal Z rw gap point ha ra t ht).mp be _ ib

#print axioms gh_union_marked_rank_iff
#print axioms gh_union_principal_inside
#print axioms gh_union_principal_step
#print axioms gh_union_below_principal
#print axioms gh_union_principal_supremum
end UltimateL.Intro.RankMarker
