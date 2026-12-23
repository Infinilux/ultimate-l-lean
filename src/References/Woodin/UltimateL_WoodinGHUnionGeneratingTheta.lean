import UltimateL_WoodinGHUnionTraceGap
import UltimateL_WoodinGHUnionSeedRankLaw

/-! A generating marked gap leaves no intermediate seed above the principal Wadge rank. This includes non-real parameters, in particular the old pointclass itself. -/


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

include th t ht in
theorem gh_union_theta_top (all : ∀ z, La_d T z) : β = θ := by
  have ob := gh_seed_theta_ordinal Z t ht
  obtain ⟨b,rfl,tb⟩ := ht
  obtain ⟨j,jb⟩ := tb.2.1.1
  have ne : ∃ i, M.mem i b.val := ⟨j.val,jb⟩
  rcases KP.ordinal_trichotomy_l K ob th.1 with eq|lt|gt
  · exact eq
  · apply False.elim
    apply th.2.2 b.val lt
    refine ⟨ne,?_⟩
    rintro ⟨F,fn,onto⟩
    exact KP.mem_irrefl_d K b.val
      ((gh_seed_norm_at_iff_internal_theta Z t ob ne tb).mp ⟨F,all F,fn,onto⟩)
  exact (th.2.1.2 (by
    obtain ⟨F,_,fn,onto⟩ := (gh_seed_norm_at_iff_internal_theta Z t th.1 th.2.1.1 tb).mpr gt
    exact ⟨F,fn,onto⟩)).elim

include rw gap point ra t ht in
theorem gh_union_generating_top (gen : GhGeneratingTests (M:=M) R x f g) :
    (GhInternalMarkedWitness Z t x f g ↔ β = θ) ∧ (M.mem ρ β ↔ β = θ) ∧
    ((∀ z, La_d T z) ↔ β = θ) := by
  have ranked := gh_union_marked_rank_iff Z rw gap point ra t ht
  have generates := gh_union_generating_iff Z gap point gen t
  have ord := gh_union_ranked_theta Z gap.real gap.theta rw (unary_wadge_semilinearity_of_ad Z gap.real gap.ad)
  have iff' : GhInternalMarkedWitness Z t x f g ↔ β = θ := by
    refine ⟨fun hit => gh_union_theta_top Z gap.theta t ht (generates.mp hit),fun eq => ranked.mpr ?_⟩
    rw [eq,← ord]
    exact (rw.2.2.1.bound_l ra).2
  exact ⟨iff',ranked.symm.trans iff',generates.symm.trans iff'⟩

include rw gap point ha ra in
theorem gh_union_proper_supremum (gen : GhGeneratingTests (M:=M) R x f g) :
    η = θ ∧ ∀ i, M.mem i ρ ↔ ∃ B T, M.MemberSubset B R ∧
      ∃ s : Seed (M:=M) B R T, ∃ β, ThetaAt Z s β ∧ (¬ ∀ z, La_d T z) ∧ M.mem i β := by
  have eq := (gh_union_generating_top Z rw gap point ra point.2.1 ha gen).2.1.mp
    (gh_union_principal_inside Z rw gap point ha ra)
  refine ⟨eq,?_⟩
  intro i
  rw [gh_union_principal_supremum Z rw gap point ha ra i]
  constructor
  · rintro ⟨B,T,br,s,β,hs,lt,ib⟩
    exact ⟨B,T,br,s,β,hs,fun all => KP.mem_irrefl_d K β
      ((eq.trans (gh_union_theta_top Z gap.theta s hs all).symm) ▸ lt),ib⟩
  rintro ⟨B,T,br,s,β,hs,no,ib⟩
  have notlt := fun h => no ((gh_union_generating_iff Z gap point gen s).mp
    ((gh_union_marked_rank_iff Z rw gap point ra s hs).mpr h))
  refine ⟨B,T,br,s,β,hs,(gh_union_below_principal Z rw gap point ha ra s hs).mpr ?_,ib⟩
  have ord := (gh_seed_theta_ordinal Z point.2.1 ha).mem (gh_union_principal_inside Z rw gap point ha ra)
  rcases KP.ordinal_trichotomy_l K (gh_seed_theta_ordinal Z s hs) ord with e|lt|gt
  · exact e ▸ fun _ => id
  · exact ord.transitive.memberSubset lt
  exact (notlt gt).elim

#print axioms gh_union_theta_top
#print axioms gh_union_generating_top
#print axioms gh_union_proper_supremum
end UltimateL.Intro.RankMarker
