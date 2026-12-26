import UltimateL_WoodinGHWoodinProductHull

/-! # One actual derived ground and one algebra for all exterior reals

The fibres, their Boolean algebras, their charts, their generics, the
product H∞, the transitive embedding, and the two-sided real/filter hull
are all obtained from the original fine countably complete ultrafilter
and ground parameter. Nothing resembling a derived model or a scale is
assumed. This is exactly the generic-hull assertion of (2.2)–(2.3), not
yet the subsequent small factor and forcing assertion (4.1). -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 1200000

theorem actual_hulls {w S D R U : M.Domain} (base : M.Domain) (hw : M.IsOmega w) (dc : Dc_d J w)
    (space : Fseq_space_d J w w S) (u : Maximal_d (ℳ:=M) D U) (cc : Cc_d w D U)
    (fine : ∀ x, M.mem x R → ∃ A, M.mem A U ∧ ∀ i, M.mem i A → M.mem x i) :
    ∃ (P F : M.Domain) (params : Fn0_d D P F) (B O z L C : Section D F),
      (∀ i p, Rd_entry_d i p F ↔ M.mem i D ∧ KPair_d M p base i) ∧
      (∀ i : Index D, GhWideFibre Z w S (param params i) i.val (val B i) (val O i) (val z i) (val L i) (val C i)) ∧
      let H := model Z u.1 F
      let W := ZFC.models_zf_l (model_zfc Z params u)
      let e := fullMap Z hw dc params u cc
      Cba_d (kp_pair_l (ZF.modelsKP W)) (germ u.1 B) (germ u.1 O) (germ u.1 z) ∧
      ∀ x, M.mem x R → Fn0_d w w x → ∃ (T G : M.Domain),
        (∀ (i : Index D) q, Rd_entry_d i.val q T ↔ M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x) ∧
        M.MemberSubset G (e.map (germ u.1 B)) ∧ (∀ p, M.mem (e.map p) G ↔ point u.1 T p) ∧
        let G₀ := fun p => M.mem (e.map p) G
        let E := extension_l H W (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀
        Generic_d H (germ u.1 B) (germ u.1 O) (germ u.1 z) G₀ ∧
        ∃ (j : FullMap E M) (g : E.Domain), j.map g=G ∧ Adjoined e x j := by
  obtain ⟨P,F,params,B,O,z,L,C,pack,rows,ba,points⟩ := gh_woodin_actual_point_product Z base hw space u fine
  refine ⟨P,F,params,B,O,z,L,C,pack,rows,ba,fun x xr fx => ?_⟩
  obtain ⟨T,tag,gen⟩ := points x xr
  obtain ⟨A,au,large⟩ := fine x xr
  have odes (i : Index D) := (ob_pair_components_l Z (param params i) (ob_parameter_l Z _) ((pack _ _).mp (param_entry params i)).2).2
  obtain ⟨G,small,rd,gg⟩ := bare_point Z hw dc params u cc space B O z L C rows odes ba fx ⟨A,au,fun i hi => large i.val hi⟩ tag gen
  exact ⟨T,G,tag,small,rd,gg⟩

#print axioms actual_hulls
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
