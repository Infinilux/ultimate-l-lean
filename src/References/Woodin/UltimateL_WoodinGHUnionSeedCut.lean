import UltimateL_WoodinGHUnionSeedCode

/-! The quotient height detects exactly when every set of reals in a relative model is SCS in the ambient model. -/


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
variable (un : GhSCSUniverse Z w R f g U)

variable {κ δ η ν ξ α β γ ε : M.Domain}

variable (height : GhUnionHeight (M:=M) U δ) (card : M.IsCardinal J δ)
variable (seed : Seed (M:=M) B R S) (bound : ThetaAt Z seed β)

include real idx ad dc th seed in
set_option maxHeartbeats 2000000 in
theorem gh_union_quotient_of_seed (closed : ∀ Y, M.MemberSubset Y R → La_d S Y → GhTwoSuslin Z w R Y)
    (ts : La_d S T) (fs : La_d S F) (tr : M.TransitiveSet T)
    (fn : M.IsSetFunctionFromTo J F R T) (onto : M.IsSetSurjectiveOnto J F R T) :
    GhSCSQuotient Z w R f g T := by
  obtain ⟨Y,ys,yr,read⟩ := gh_union_entry_in_seed Z real seed ts fs
  have p := (gh_martin_two_suslin Z real ad dc th (closed _ yr ys)).1
  obtain ⟨l,r,co,split⟩ := gh_coordinates_split Z real
  have rr {u} (h : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K h)
  have cmp : GhBinaryTest Z w R θ (GhRankLt (M:=M) T F) := by
    apply gh_pc_binary Z real ad dc th co
    exact ⟨Y,p,fun t tf => read t _ _ (rr tf) (rr (co.1.2.2 t tf)) (rr (co.2.1.2.2 t tf)) (split t tf)⟩
  apply gh_union_of_binary Z real idx ad dc th tr fn onto (test:=GhRankLt (M:=M) T F) @cmp
  intro a b i j ai bj
  exact gh_union_less_iff Z fn ai bj

include real idx ad dc th un height card seed bound in
set_option maxHeartbeats 1900000 in
theorem gh_union_seed_theta_iff :
    M.MemberSubset β δ ↔ ∀ Y, M.MemberSubset Y R → La_d S Y → GhTwoSuslin Z w R Y := by
  have ord := gh_seed_theta_ordinal Z seed bound
  constructor
  · intro le Y yr ys
    apply Classical.byContradiction
    intro no
    have lt := gh_union_theta_above Z real idx ad dc th un height card seed bound yr ys
      (fun p => no (gh_two_suslin_of_presented Z real ad dc th p))
    exact KP.mem_irrefl_d K δ (le _ lt)
  intro closed
  rcases KP.ordinal_trichotomy_l K ord card.1 with eq|lt|gt
  · exact eq ▸ fun _ => id
  · exact card.1.transitive.memberSubset lt
  have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
  obtain ⟨b,rfl,bt⟩ := bound
  obtain ⟨F,fs,fn,onto⟩ := (gh_seed_norm_at_iff_internal_theta Z seed card.1 ⟨w,wd⟩ bt).mpr gt
  have ds := la_ordinal_l S (ZF.models_kpi_l Z) seed.transitive card.1
  have q := gh_union_quotient_of_seed Z real idx ad dc th seed closed ds fs card.1.transitive fn onto
  exact (KP.mem_irrefl_d K δ ((height δ).mpr
    ⟨gh_union_carrier_member Z real idx ad dc un q,card.1⟩)).elim

include real idx ad dc th un height seed bound in
theorem gh_union_height_le_seed (contains : ∀ Y, GhTwoSuslin Z w R Y → La_d S Y) :
    M.MemberSubset δ β := by
  have ord := gh_seed_theta_ordinal Z seed bound
  intro κ kd
  obtain ⟨ku,ok⟩ := (height _).mp kd
  obtain ⟨η,oh,su⟩ := KP.ordinal_successor_l K ok
  have q := gh_union_norm_quotient Z real idx ad dc th oh
    (gh_union_successor_norm Z real idx ad dc th un ok su ku)
  obtain ⟨_,F,fs,fn,onto⟩ := gh_union_quotient_map_in_seed Z real idx ad dc th seed contains q
  obtain ⟨b,rfl,bt⟩ := bound
  have hb := (gh_seed_norm_at_iff_internal_theta Z seed oh ⟨κ,su.predecessor_mem⟩ bt).mp
    ⟨F,fs,fn,onto⟩
  exact ord.transitive η hb κ su.predecessor_mem

include real idx ad dc th un height card seed bound in
theorem gh_union_seed_equal_iff (contains : ∀ Y, GhTwoSuslin Z w R Y → La_d S Y) :
    β = δ ↔ ∀ Y, M.MemberSubset Y R → La_d S Y → GhTwoSuslin Z w R Y := by
  rw [← gh_union_seed_theta_iff Z real idx ad dc th un height card seed bound]
  have le := gh_union_height_le_seed Z real idx ad dc th un height seed bound contains
  exact ⟨fun eq => eq ▸ fun _ => id,fun sub => Z.1.eq_of_same_members β δ (fun i => ⟨sub i,le i⟩)⟩

#print axioms gh_union_quotient_of_seed
#print axioms gh_union_seed_theta_iff
#print axioms gh_union_height_le_seed
#print axioms gh_union_seed_equal_iff
end UltimateL.Intro.RankMarker
