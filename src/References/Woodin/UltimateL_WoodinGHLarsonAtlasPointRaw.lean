import UltimateL_WoodinGHLarsonCoordinatePoint
import UltimateL_WoodinGHLarsonOrdinalRelabel

/-! The labelled incidence relation is exactly the renumbered point
filter, so its local code properties follow for the very same x. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_local_code_point_of_filter
    {w A P Q B τ T x d F : M.Domain}
    (g : GhLarsonFilterOn P Q B A F) (v : GhLarsonValueOn w τ F x)
    (read : ∀ p, Rd_entry_d d p T ↔ M.mem p F)
    (pA : M.MemberSubset P A)
    (on : ∀ p q, Rd_entry_d p q Q → M.mem q P)
    (dig : ∀ p n m, GhLarsonNamePair τ p n m → M.mem n w) :
    GhLarsonLocalCodePoint (M:=M) A P Q B τ T x d := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · obtain ⟨p,pF⟩ := g.2.2.1
    exact ⟨p,g.2.1 p pF,(read p).mpr pF⟩
  · intro p dp
    have pF := (read p).mp dp
    exact ⟨g.2.1 p pF,g.1 p pF⟩
  · intro p q dp pq
    have qP := on p q pq
    exact (read q).mpr (g.2.2.2.1 p ((read p).mp dp) q qP (pA q qP) pq)
  · intro p q dp dq
    obtain ⟨r,rF,rp,rq⟩ := g.2.2.2.2.1 p ((read p).mp dp) q ((read q).mp dq)
    exact ⟨r,g.2.1 r rF,(read r).mpr rF,rp,rq⟩
  · intro i C ia di
    obtain ⟨p,pF,pc⟩ := g.2.2.2.2.2 i ia C di
    exact ⟨p,g.2.1 p pF,(read p).mpr pF,pc⟩
  · intro i a xa
    obtain ⟨_,p,pF,pa⟩ := (v i a).mp xa
    exact ⟨p,g.2.1 p pF,(read p).mpr pF,pa⟩
  · intro p i a dp pa
    exact (v i a).mpr ⟨dig p i a pa,p,(read p).mp dp,pa⟩

#print axioms gh_larson_local_code_point_of_filter
end UltimateL.Intro.RankMarker
