import RecoveryRouteColSolovayFull
import ColumnGenericSubsetTransfer
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1500000

include Z in
theorem relative_countable_ordinal_subset_transfer {w R o S T c x U V α a : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (tord : ∀ a,M.mem a T → M.IsOrdinal a)
    (cone : ∀ y,M.mem y R → RelLe (M:=M) o c y → RelativeIncl (M:=M) R S T y)
    (xr : M.mem x R) (cx : RelLe (M:=M) o c x)
    (su : Seed (M:=M) S x U) (tv : Seed (M:=M) T x V)
    (oa : M.IsOrdinal α) (ct : M.CardinalLessOrEqual J α w)
    (aU : La_d U a) (sub : M.MemberSubset a α) :
    La_d V a := by
  by_cases ne : ∃ d,M.mem d α
  · let W := relativeModel Z V
    let CW := ordinal_real_relative_zfc Z real.1 tord (fn0_of_function_l K ((real.2 x).mp xr)) tv
    let TW := ZFC.models_zf_l CW
    let e : FullMap W M := ⟨Subtype.val,(la_inner_l Z tv.transitive).inj,(la_inner_l Z tv.transitive).full⟩
    let w0 : W.Domain := ⟨w,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (real.1.isOrdinal K)⟩
    let α0 : W.Domain := ⟨α,la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive oa⟩
    have ww := la_omega_l V Z tv.transitive real.1
    obtain ⟨P,L,C,B,H,F,G,space,O,order,prod,subF,subG,genF,genG,genH,genFG⟩ :=
      countable_collapse_product CW Z e (γ:=α0) ww real ad dc ct
    obtain ⟨b,j,u,bg,ue,align⟩ := generic_subset_transfer Z real cone xr cx su tv oa ne aU sub CW space order O subF genF
    obtain ⟨d,k,v,dg,ve,align'⟩ := generic_subset_transfer Z real cone xr cx su tv oa ne aU sub CW space order O subG genG
    have same := ue.trans ve.symm
    have sub' : M.MemberSubset (j.map u) (e.map α0) := ue.symm ▸ sub
    obtain ⟨A,Ae⟩ := actual_mutually_generic_subset_descends TW Z O O prod genF genG genFG
      (genF.proper b bg).1 (genG.proper d dg).1 e j k align align' same sub'
    have eq : A.val=a := Ae.trans ue
    exact eq ▸ A.property
  · have ae : ∀ z,¬ M.mem z a := fun z za=>ne ⟨z,sub z za⟩
    exact la_ordinal_l V (ZF.models_kpi_l Z) tv.transitive (Structure.IsOrdinal.of_no_members ae)

#print axioms relative_countable_ordinal_subset_transfer
end UltimateL.RouteCol
