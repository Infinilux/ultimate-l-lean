import UltimateL_WoodinGHJoinedEscape
import UltimateL_WoodinGHOrdinalTwoSmallTrees

/-! The first omitted degree is forced by any Suslin set which is not
co-Suslin. No assumption of universality or a largest Suslin cardinal is
needed for the identification. The alphabet of a pulled-back tree may
change. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R Y U F κ θ I x f g D : M.Domain}
variable (real : Baire_d J w R) (th : Theta J R θ)

include real in
theorem gh_baire_ordinal_continuous (map : Map (M:=M) w R F) : GhOrdinalContinuous w w R R F := by
  refine ⟨map.1,?_⟩
  intro a ar b br ab i iw
  obtain ⟨n,nw,mod⟩ := prefix_modulus Z real map ar br ab i iw
  refine ⟨n,nw,?_⟩
  intro c cr agree d dr cd
  have short : Initial (M:=M) n a c := fun k kn v kv =>
    (agree k kn v (((real.2 a).mp ar).output_mem_of_pairMember kv)).mp kv
  have near := mod c cr d dr cd short
  intro k ki v _
  refine ⟨near k ki v,fun kv => ?_⟩
  obtain ⟨u,_,ku⟩ := ((real.2 b).mp br).2.2 k (real.1.transitive K i iw k ki)
  exact (((real.2 d).mp dr).1.2 k u v (near k ki u ku) kv) ▸ ku

include real th in
theorem gh_suslin_of_reduces (yr : M.MemberSubset Y R)
    (red : Reduces (M:=M) w R Y U)
    (ord : M.IsOrdinal κ) (tree : GhOrdinaryProjection Z w κ U) :
    ∃ α, M.mem α θ ∧ GhOrdinaryProjection Z w α Y := by
  obtain ⟨F,map,read⟩ := red
  have pre : GhOrdinalPreimage (M:=M) R U F Y := by
    refine ⟨yr,?_⟩
    intro y hy
    constructor
    · intro yY
      obtain ⟨u,ur,yu⟩ := map.1.2.1 y hy
      exact ⟨u,(read y hy u ur yu).mp yY,yu⟩
    rintro ⟨u,hu,yu⟩
    exact (read y hy u (map.1.bound_l yu).2 yu).mpr hu
  obtain ⟨α,Q,H,T,at',p,s,t,law⟩ :=
    gh_ordinal_small_pullback Z real th real.2 (gh_baire_ordinal_continuous Z real map) pre ord tree
  exact ⟨α,at',Q,H,T,p,s,t,law⟩

variable (gap : GhIndexedGap Z w R θ I x f g)
variable (ur : M.MemberSubset U R) (ord : M.IsOrdinal κ)
    (tree : GhOrdinaryProjection Z w κ U) (miss : ¬ GhTwoSuslin Z w R U)

include gap ur ord tree in
theorem gh_suslin_strict_predecessor (yr : M.MemberSubset Y R)
    (lt : WadgeStrict (D:=M) w R Y U) : GhTwoSuslin Z w R Y := by
  obtain ⟨C,cm⟩ := cm_exists_l K R Y
  have cr : M.MemberSubset C R := fun z h => ((cm z).mp h).1
  have back := (unary_wadge_semilinearity_of_ad Z gap.real gap.ad Y U C yr ur cm).resolve_left lt.2
  obtain ⟨α,at',p⟩ := gh_suslin_of_reduces Z gap.real gap.theta yr lt.1 ord tree
  obtain ⟨β,bt,q⟩ := gh_suslin_of_reduces Z gap.real gap.theta cr back ord tree
  exact ⟨yr,C,α,β,cm,gap.theta.1.mem at',p,gap.theta.1.mem bt,q⟩

include gap ur ord tree miss in
theorem gh_one_sided_boundary (yr : M.MemberSubset Y R) :
    GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I U Y := by
  constructor
  · intro p red
    exact miss (gh_two_suslin_of_presented Z gap.real gap.ad gap.dc gap.theta
      (gh_presented_down Z gap.real gap.ad gap.dc gap.theta gap.finite p red))
  intro no
  have lt := gh_wadge_strict_of_not_reverse Z gap.real gap.finite
    (unary_wadge_semilinearity_of_ad Z gap.real gap.ad) yr ur no
  exact (gh_martin_two_suslin Z gap.real gap.ad gap.dc gap.theta
    (gh_suslin_strict_predecessor Z gap ur ord tree yr lt)).1

include gap ur ord tree miss in
theorem gh_one_sided_first_degree (dr : M.MemberSubset D R)
    (first : ∀ Y, M.MemberSubset Y R →
      (GhPresented Z w R θ Y ↔ ¬ GhSignedReducible Z R I D Y)) :
    GhSignedReducible Z R I U D ∧ GhSignedReducible Z R I D U := by
  have dd := (gh_signed_iff_either_reduces Z gap.real gap.finite dr).mpr (either_reduces_refl Z gap.real)
  constructor
  · exact Classical.byContradiction fun no => (first D dr).mp
      ((gh_one_sided_boundary Z gap ur ord tree miss dr).mpr no) dd
  · exact Classical.byContradiction fun no =>
      miss (gh_two_suslin_of_presented Z gap.real gap.ad gap.dc gap.theta ((first U ur).mpr no))


/- No parameterized universal set is needed to dominate *all* ordinary
Suslin sets by the same native U, and no sign flip is needed. -/
include gap ur ord tree miss in
theorem gh_one_sided_complete {α} (yr : M.MemberSubset Y R)
    (oa : M.IsOrdinal α) (sy : GhOrdinaryProjection Z w α Y) :
    Reduces (M:=M) w R Y U := by
  obtain ⟨C,cm⟩ := cm_exists_l K R U
  have cr : M.MemberSubset C R := fun z h => ((cm z).mp h).1
  refine (unary_wadge_semilinearity_of_ad Z gap.real gap.ad U Y C ur yr cm).resolve_right ?_
  intro r
  obtain ⟨β,bt,p⟩ := gh_suslin_of_reduces Z gap.real gap.theta cr r oa sy
  exact miss ⟨ur,C,κ,β,cm,ord,tree,gap.theta.1.mem bt,p⟩

/- In the one-sided branch *one* code suffices, chosen on the missing
side. It strictly dominates the entire native real powerset. -/
include real ur ord tree miss in
theorem gh_one_sided_escape {D V : Structure.{0}} (W : D.Models ZF) (B : V.Models ZF)
    (e : FullMap M D) (j : FullMap D V)
    (hi : Baire_d (kp_pair_l (ZF.modelsKP W)) (e.map w) (e.map R))
    (ad : AD_d (kp_pair_l (ZF.modelsKP W))) (rc : Rcc_d J w R)
    (cm : Cm_d R U Y) {L}
    (neg : GhJoinedExternalScale W B j (e.map w) (e.map R) (e.map Y) L) :
    GhAboveNative e w R L := by
  apply gh_above_native_of_missing Z W e real hi ad neg.1
  intro inside
  have yr : M.MemberSubset Y R := fun z h => ((cm z).mp h).1
  obtain ⟨β,ob,q⟩ := gh_joined_projection_back Z W B e j real rc yr neg inside
  exact miss ⟨ur,Y,κ,β,cm,ord,tree,ob,q⟩

#print axioms gh_baire_ordinal_continuous
#print axioms gh_suslin_of_reduces
#print axioms gh_suslin_strict_predecessor
#print axioms gh_one_sided_boundary
#print axioms gh_one_sided_first_degree
#print axioms gh_one_sided_complete
#print axioms gh_one_sided_escape
end UltimateL.Intro.RankMarker
