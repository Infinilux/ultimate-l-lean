import UltimateL_WoodinGHLeastOriginalModel
import UltimateL_WoodinGHGeneratorRoot

/-! For the actual original ready shell, an A already in L(R) yields
the same ordinary fixed test inside L(R). For the signed-minimal graph
it also yields the same x ordinal-definable there; no presupposition
about x remaining OD in a smaller model is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem gh_actual_root_graph_in_empty_generator
    {w R θ f g x A S U e V : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet U) (su : M.mem S U) (ready : GhReadyAt S U su)
    (root : GhNativeRootDecoder (M:=M) U x decode)
    (empty : ∀ a, ¬ M.mem a e) (low : Seed (M:=M) e R V)
    (named : La_d V A) :
    ∃ E, M.MemberSubset E R ∧ La_d V E ∧ GhFixedGoal (M:=M) x f g E R := by
  have er : M.MemberSubset e R := fun a ae => (empty a ae).elim
  have nr := (gh_named_root_iff_named_generator Z real th low xr decode decode_closed).mpr
    ⟨A,S,U,named,ar,seed,tr,⟨su,ready⟩,root⟩
  exact (gh_named_original_root_iff_alternative_graph Z real dc th er low xr idx decode decode_closed).mp nr

theorem gh_minimum_root_graph_and_od_in_empty_generator
    {w R θ f g x A S U e V E I : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (finite : Fseq_space_d J w w I) (mn : GhDegreeMinimum Z R I)
    (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (tr : M.TransitiveSet U) (su : M.mem S U) (ready : GhReadyAt S U su)
    (root : GhNativeRootDecoder (M:=M) U x decode)
    (empty : ∀ a, ¬ M.mem a e) (low : Seed (M:=M) e R V)
    (named : La_d V A) (er : M.MemberSubset E R) (yes : GhFixedGoal (M:=M) x f g E R)
    (minimum : ∀ H, M.MemberSubset H R → GhFixedGoal (M:=M) x f g H R →
      EitherReduces (M:=M) w R E H) :
    La_d V E ∧ ∃ y : (relativeModel Z V).Domain, y.val=x ∧ Od_d y := by
  have es : M.MemberSubset e R := fun a ae => (empty a ae).elim
  have nr := (gh_named_root_iff_named_generator Z real th low xr decode decode_closed).mpr
    ⟨A,S,U,named,ar,seed,tr,⟨su,ready⟩,root⟩
  have le := gh_least_graph_in_named_root Z real dc th finite idx xr er minimum es low nr
  exact ⟨le,(gh_least_graph_iff_seed_od Z real dc th finite mn idx xr er yes minimum es low).mp le⟩

#print axioms gh_actual_root_graph_in_empty_generator
#print axioms gh_minimum_root_graph_and_od_in_empty_generator
end UltimateL.Intro.RankMarker
