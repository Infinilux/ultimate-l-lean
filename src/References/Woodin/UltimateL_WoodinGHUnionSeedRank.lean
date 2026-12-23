import UltimateL_WoodinGHUnionRankImage
import UltimateL_WoodinGHSeedCone
import UltimateL_WoodinGHShortCutFamily
import UltimateL_WoodinGHPrincipalTheta

/-! The real subsets of L(B,R) form precisely the initial segment of the ambient Wadge order cut out by its own Theta. The seed parameter B need not be a set of reals. -/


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

variable (rw : RankedWadge (D:=M) w R Q α G)
variable (semi : UnaryWadgeSemilinearity (D:=M) w R)

variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

include real rw semi seed bound in
set_option maxHeartbeats 3900000 in
theorem gh_union_seed_ranking :
    ∃ P F, (∀ A, M.mem A P ↔ M.MemberSubset A R ∧ La_d S A) ∧
      GhUnionSubrank (M:=M) w R P β F ∧
      (∀ A, M.mem A P → ∀ C, M.MemberSubset C R → ¬ WadgeStrict w R A C → M.mem C P) := by
  obtain ⟨b,rfl,tb⟩ := bound
  let N := relativeModel Z S
  let W := la_model_zf_l S Z seed.transitive
  let e : FullMap N M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let R' := seed.real Z
  obtain ⟨v,rv⟩ := Wadge.reflect_reals Z W (la_inner_l Z seed.transitive) (r:=R') real
  have ev : e.map v = w := KP.kp_omega_image_eq_l (ZF.modelsKP W) K e.map e.inj e.full rv.1 real.1
  have up : Baire_d J (e.map v) (e.map R') := ev.symm ▸ real
  have semi' : UnaryWadgeSemilinearity (D:=M) (e.map v) (e.map R') := ev.symm ▸ semi
  have rw' : RankedWadge (D:=M) (e.map v) (e.map R') Q α G := ev.symm ▸ rw
  obtain ⟨P,pow⟩ := ZF.exists_powerSet W R'
  obtain ⟨F,rank⟩ := gh_union_theta_image Z W e rv up semi' rw' tb pow
  rw [ev] at rank
  have trace A : M.mem A (e.map P) ↔ M.MemberSubset A R ∧ La_d S A := by
    constructor
    · intro ap
      obtain ⟨a,ha,rfl⟩ := (e.full _ _).mp ap
      exact ⟨(image_subset_iff_l e.map e.inj e.full).mpr ((pow _).mp ha),a.property⟩
    rintro ⟨ar,sa⟩
    let a : N.Domain := ⟨A,sa⟩
    exact (e.full P A).mpr ⟨a,(pow a).mpr ((image_subset_iff_l e.map e.inj e.full).mp ar),rfl⟩
  refine ⟨e.map P,e.map F,trace,rank,?_⟩
  intro A ap C cr no
  obtain ⟨ar,sa⟩ := (trace A).mp ap
  obtain ⟨I,finite⟩ := ZF.fseq_space_exists_l J Z real.1 w
  have red : GhSignedReducible Z R I C A := Classical.byContradiction fun miss =>
    no (gh_wadge_strict_of_not_reverse Z real finite semi ar cr miss)
  obtain ⟨V,u⟩ := seed_exists Z A R
  exact (trace C).mpr ⟨cr,gh_real_seed_monotone_param Z seed sa u
    (gh_real_set_in_seed_of_signed Z real finite u cr red)⟩

include real rw semi seed bound in
theorem gh_union_seed_rank_iff (ha : Rd_entry_d A ρ G) :
    La_d S A ↔ M.mem ρ β := by
  obtain ⟨P,F,trace,sub,down⟩ := gh_union_seed_ranking Z real rw semi seed bound
  have ar := (rw.1 A).mp (rw.2.2.1.bound_l ha).1
  exact ((trace A).trans (and_iff_right ar)).symm.trans
    (gh_union_subrank_cut Z rw (gh_seed_theta_ordinal Z seed bound) sub down ha)

include real rw semi seed bound in
theorem gh_union_seed_ordinal_cut :
    ∃ P, (∀ A, M.mem A P ↔ M.MemberSubset A R ∧ La_d S A) ∧
      WadgeOrdinalCut (D:=M) w R β P ∧ Od_d (M:=M) P := by
  obtain ⟨P,F,trace,sub,down⟩ := gh_union_seed_ranking Z real rw semi seed bound
  have ob := gh_seed_theta_ordinal Z seed bound
  have cut : WadgeOrdinalCut (D:=M) w R β P := by
    refine ⟨Q,α,G,rw,fun A => ⟨fun ap => ?_,?_⟩⟩
    · obtain ⟨i,ib,ai⟩ := sub.2.1 A ap
      exact ⟨(rw.1 A).mpr (sub.1 _ ap),i,ib,gh_union_subrank_agrees Z rw ob sub down ib ap ai⟩
    rintro ⟨_,i,ib,ai⟩
    exact (gh_union_subrank_cut Z rw ob sub down ai).mpr ib
  exact ⟨P,trace,cut,od_of_wadge_ordinal_cut Z real ob cut⟩

#print axioms gh_union_seed_ranking
#print axioms gh_union_seed_rank_iff
#print axioms gh_union_seed_ordinal_cut
end UltimateL.Intro.RankMarker
