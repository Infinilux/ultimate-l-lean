import UBOrdinalAttractorFixed
import YesMetaZFC.SetTheory.Descriptive.Game.ClosedDeterminacy
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

set_predicate OrdArenaEdge / ordArenaEdge_m (w X s t) in M using Z, Z.1,I :=
  ⟪∃ x ∈ X, fseq_end_sat_l(w,t,s,x)⟫
set_predicate OrdOpenTurn / ordOpenTurn_m (w X J s) in M using Z.1 :=
  ⟪∃ n ∈ w, Fn0_d(n,X,s) ∧ n ∉ J⟫

include Z in
theorem make_ordinal_arena {w X F J T : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w X F) :
    ∃ E B U Q H r, RankedAttractor Z F E B U Q H r ∧
      (∀ s t, Rd_entry_d s t E ↔ M.mem s F ∧ M.mem t F ∧ OrdArenaEdge Z w X s t) ∧
      (∀ s, M.mem s B ↔ M.mem s F ∧ ¬ M.mem s T) ∧
      (∀ s, M.mem s U ↔ M.mem s F ∧ OrdOpenTurn (M:=M) w X J s) := by
  -- Keep the existing public parameter for compatibility.
  have _ := hw
  have _ := space
  obtainₛ E,rel,er := ⟪s,t ∈ F | OrdArenaEdge(w,X,s,t)⟫ using I
  obtainₛ B,br := ⟪s ∈ F | s ∉ T⟫
  obtainₛ U,ur := ⟪s ∈ F | OrdOpenTurn(w,X,J,s)⟫
  obtain ⟨Q,H,r,h⟩ := attractor_fixed_rank Z (F:=F) (E:=E) (B:=B) (U:=U)
  exact ⟨E,B,U,Q,H,r,h,er,br,ur⟩

include Z in
theorem arena_turn {w X F J s n U : M.Domain}
    (hw : M.IsOmega w) (space : Fseq_space_d I w X F)
    (ur : ∀ s, M.mem s U ↔ M.mem s F ∧ OrdOpenTurn (M:=M) w X J s)
    (nw : M.mem n w) (sF : M.mem s F) (sf : M.IsSetFunctionFromTo I s n X) :
    M.mem s U ↔ ¬ M.mem n J := by
  -- Keep the existing public parameter for compatibility.
  have _ := hw
  have _ := space
  constructor
  · intro su
    obtain ⟨_,m,mw,mf,mj⟩ := (ur s).mp su
    exact ((fn0_of_function_l K sf).domain_eq_l Z.1 mf).symm ▸ mj
  · intro nj
    exact (ur s).mpr ⟨sF,n,nw,fn0_of_function_l K sf,nj⟩

include Z in
theorem arena_move_exists {w X F s n x : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w X F) (nw : M.mem n w) (sf : M.IsSetFunctionFromTo I s n X)
    (xx : M.mem x X) :
    ∃ t, M.mem t F ∧ Fseq_end_d I w t s x := by
  obtain ⟨m,t,mw,tf,ends⟩ := ZF.fseq_end_exists_l I Z hw nw sf xx
  exact ⟨t,(space t).mpr ⟨m,mw,tf⟩,ends⟩

#print axioms make_ordinal_arena
#print axioms arena_turn
#print axioms arena_move_exists
end UltimateL.HODSeat.UBScaleSource
