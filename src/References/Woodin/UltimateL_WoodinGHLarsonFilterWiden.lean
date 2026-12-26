import UltimateL_WoodinGHLarsonConcreteCheck

/-! Changing only the filter's address bound does not change a
genericity test once the entire code is supported in the smaller set. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}}

theorem gh_larson_filter_widen {P Q B X Y G : M.Domain}
    (sub : M.MemberSubset X Y) (legal : ∀ a, GhLarsonLegalLabel P B a → M.mem a X) :
    GhLarsonFilterOn P Q B X G ↔ GhLarsonFilterOn P Q B Y G := by
  constructor
  · rintro ⟨gp,gx,ne,up,dir,hit⟩
    exact ⟨gp,fun a ag => sub a (gx a ag),ne,
      fun p pg q qp _ pq => up p pg q qp (legal q (.inl qp)) pq,dir,
      fun i _ R ir => hit i (legal i (.inr ⟨R,ir⟩)) R ir⟩
  · rintro ⟨gp,_,ne,up,dir,hit⟩
    exact ⟨gp,fun a ag => legal a (.inl (gp a ag)),ne,
      fun p pg q qp qx pq => up p pg q qp (sub q qx) pq,dir,
      fun i ix R ir => hit i (sub i ix) R ir⟩

#print axioms gh_larson_filter_widen
end UltimateL.Intro.RankMarker
