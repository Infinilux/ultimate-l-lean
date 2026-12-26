import ColumnVpGameInterface
import ColumnEnumBits
import OrdGameContinuity
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate NatQuad / natQuad_m (t i j n k) in M using Z,J :=
 ⟪∃ l,NatTriple(i,j,n,l) ∧ Oc_pair_d(t,l,k)⟫

include Z in
theorem nat_quad_exists {w t i j n : M.Domain} (hw : M.IsOmega w)
    (tw : M.mem t w) (iw : M.mem i w) (jw : M.mem j w) (nw : M.mem n w) :
    ∃ k,M.mem k w ∧ NatQuad Z t i j n k := by
  obtain ⟨l,lw,il⟩ := nat_triple_exists Z hw iw jw nw
  obtain ⟨k,tk⟩ := oc_pair_exists_l J Z ((hw.isOrdinal K).mem tw) ((hw.isOrdinal K).mem lw)
  exact ⟨k,oc_pair_natural_l J Z hw tw lw tk,l,il,tk⟩

include Z in
theorem nat_quad_injective {t i j n t' i' j' n' k : M.Domain}
    (x : NatQuad Z t i j n k) (y : NatQuad Z t' i' j' n' k) :
    t=t' ∧ i=i' ∧ j=j' ∧ n=n' := by
  obtain ⟨l,il,lk⟩ := x
  obtain ⟨d,id,dk⟩ := y
  obtain ⟨rfl,rfl⟩ := oc_pair_injective_l J Z lk dk
  exact ⟨rfl,nat_triple_injective Z il id⟩
end UltimateL.RouteCol

