import UltimateL_WoodinGHLarsonFilterOperations

/-! Global reading soundness from the same-N countable slice. The
local soundness hypothesis is precisely the transport of the actual
ordinal-relational code along the returned isomorphism. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_larson_diagonal_global_sound
    {w X P Q B τ E D U κ z H YSpace V G L Good : M.Domain}
    (hw : M.IsOmega w) (ord : M.IsOrdinal X) (bf : M.IsSetFunction J B)
    (bu : M.mem Good U)
    (countable : ∀ d, M.mem d Good → ∀ Y, Rd_entry_d d Y V →
      ∃ e, Fn0_d w Y e ∧ M.IsSetSurjectiveOnto J e w Y)
    (diagonal : ∀ Ar Ops, Fn0_d w w Ar → M.IsSetFunction J Ops →
      (∀ i O, Rd_entry_d i O Ops → M.IsSetFunction J O) →
      (∀ i j, M.mem i w → M.mem j w → Rd_entry_d i j Ar →
        ∀ t, Fn0_d j X t → ∃ O a, Rd_entry_d i O Ops ∧ Rd_entry_d t a O ∧ M.mem a X) →
      ∃ q, GhSameSDiagonalInput Z w D U κ z H X YSpace V G L q Ar Ops)
    (soundIso : ∀ d Y Range f, M.mem d Good → Rd_entry_d d Y V →
      M.IsSetFunctionFromTo J f Y Range → M.IsSetSurjectiveOnto J f Y Range → M.MemberSubset Range X →
      (∀ k, M.mem k w → ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f →
        (GhSliceGlobalRel (M:=M) G k a b ↔ GhSliceLocalRel (M:=M) L d k x y)) →
      ∀ F x, Fn0_d w w x → GhLarsonFilterOn P Q B Range F →
        GhLarsonValueOn w τ F x → M.mem x E) :
    ∀ F x, GhLarsonFilterOn P Q B X F → Fn0_d w w x → GhLarsonValueOn w τ F x → M.mem x E := by
  intro F x ff xf vx
  obtain ⟨Ar,Ops,arf,of,single,total,retained⟩ := gh_larson_filter_schedule Z hw ord ff vx xf bf
  obtain ⟨q,input⟩ := diagonal Ar Ops arf of single total
  obtain ⟨d,Y,Range,f,dg,dY,iso⟩ := gh_sameS_countable_slice Z input bu countable
  obtain ⟨F',_,f',v'⟩ := gh_larson_restrict_filter_of_schedule Z iso.subset ff vx
    (retained Range iso.subset iso.closed)
  exact soundIso d Y Range f dg dY iso.function iso.onto iso.subset iso.atomic F' x xf f' v'

#print axioms gh_larson_diagonal_global_sound
end UltimateL.Intro.RankMarker
