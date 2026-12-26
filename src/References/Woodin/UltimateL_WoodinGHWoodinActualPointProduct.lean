import UltimateL_WoodinGHWoodinFibreUniform
import UltimateL_WoodinGHWoodinProductGeneric

/-! Woodin 1.63 (1.1)–(1.4), (2.2) for the actual quotient-code algebras.
One fixed Boolean algebra serves all reals x. Its representatives are
internal graphs; its x-point is taken with respect to the original fine
measure and meets all dense sets of the resulting ZFC product model. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF FilterZF
open UltimateL.Sealing WoodinProduct.Hod
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3000000

theorem gh_woodin_actual_point_product {w S D R U : M.Domain} (base : M.Domain)
    (hw : M.IsOmega w) (space : Fseq_space_d J w w S) (u : Maximal_d (ℳ:=M) D U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i) :
    ∃ (P F : M.Domain) (params : Fn0_d D P F) (B O z L C : Section D F),
      (∀ i p, Rd_entry_d i p F ↔ M.mem i D ∧ KPair_d M p base i) ∧
      (∀ i : Index D, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i)) ∧
      Cba_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (model_zfc Z params u))))
        (germ u.1 B) (germ u.1 O) (germ u.1 z) ∧
      ∀ x, M.mem x R → ∃ T, (∀ (i : Index D) q, Rd_entry_d i.val q T ↔
        M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x) ∧
        Generic_d (model Z u.1 F) (germ u.1 B) (germ u.1 O) (germ u.1 z) (point u.1 T) := by
  obtain ⟨P,F,params,pack⟩ := gh_wide_local_parameters Z base D
  have os i p (ip : Rd_entry_d i p F) : Ob_d p i :=
    (ob_pair_components_l Z p (ob_parameter_l Z p) ((pack i p).mp ip).2).2
  obtain ⟨B,O,z,L,C,chart⟩ := gh_wide_fibre_sections Z hw space params os
  have row (i : Index D) := gh_wide_fibre_sound Z hw space (gh_wide_fseq_hod Z hw space (param params i))
    (os _ _ (param_entry params i)) (B:=atRow Z params i B) (O:=atRow Z params i O) (z:=atRow Z params i z)
    (L:=atRow Z params i L) (C:=atRow Z params i C) (chart i)
  refine ⟨P,F,params,B,O,z,L,C,pack,chart,
    cba Z params u B O z ⟨D,u.1.2.1,fun i _ => (row i).1⟩,?_⟩
  intro x xr
  obtain ⟨T,_,read⟩ := gh_wide_internal_point_relation Z w S B L x
  obtain ⟨A,au,ax⟩ := fine x xr
  refine ⟨T,read,point_generic Z params u B O z T ⟨A,au,fun i ia => ?_⟩⟩
  have xi := ax i.val ia
  have eq : (fun q : (hb_model_l Z (param params i)).Domain =>
      (hb_model_l Z (param params i)).mem q (atRow Z params i B) ∧ GhWideAt Z w S (val L i) q.val x) =
      fun q : (hb_model_l Z (param params i)).Domain => Rd_entry_d i.val q.val T :=
    funext fun q => propext ((read i q.val).trans (and_iff_right xi)).symm
  change Generic_d (hb_model_l Z (param params i)) (atRow Z params i B) (atRow Z params i O)
    (atRow Z params i z) (fun q => Rd_entry_d i.val q.val T)
  rw [← eq]
  exact (row i).2.2 x xi

#print axioms gh_woodin_actual_point_product
end UltimateL.Intro.RankMarker
