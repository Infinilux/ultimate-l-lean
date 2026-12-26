import ColumnNativePowerCover
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem counted_cone_native_subset_transfer {w R o S P c x A B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → CountedSubsets Z w S P y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (s : Seed (M:=M) S x A) (t : Seed (M:=M) P x B)
    (a : (relativeModel Z A).Domain) (η : M.Domain)
    (oη : M.IsOrdinal η) (ctη : M.CardinalLessOrEqual J η w)
    (sub : M.MemberSubset a.val η) :
    ∃ d : (relativeModel Z B).Domain,d.val=a.val := by
  have incl : ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R S P y :=
    fun y yr cy=>counted_subsets_capture_reals Z real (cone y yr cy)
  have av := relative_countable_ordinal_subset_transfer Z real ad dc pord incl xr cx s t oη ctη a.property sub
  exact ⟨⟨a.val,av⟩,rfl⟩
#print axioms counted_cone_native_subset_transfer
end UltimateL.RouteCol
