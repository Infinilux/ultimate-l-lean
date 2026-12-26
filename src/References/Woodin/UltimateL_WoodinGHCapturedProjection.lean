import UltimateL_WoodinGHCanonicalOmission

/-! Transfer nonemptiness of an ordinal tree in a relative HOD. The
branch in the outer universe need not be present in the relative model.
A rank in the smaller model would rule it out in the outer model too. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Maximality
open UltimateL.Intro.Remark44.Bounded
open UltimateL.Intro.WeakCollapse
variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "D" => ZFC.models_zf_l C

/-- Membership of the finite tree in a relative HOD. No requirement is
made on an outer family of branches generating the tree. -/
def GhCapturedTree (R Γ T : V.Domain) : Prop :=
  ∃ A S, V.mem A Γ ∧ ∃ s : Seed (M := V) A R S,
    ∃ t : (relativeHOD D s.transitive).Domain, t.val.val = T

set_option maxHeartbeats 2000000 in
theorem gh_captured_projection {w R Γ κ Q F T : V.Domain}
    (hw : V.IsOmega w) (ord : V.IsOrdinal κ)
    (prod : V.IsCartesianProduct (pairs C) Q w κ)
    (fs : Fseq_space_d (pairs C) w Q F) (tree : Tree_d (M := V) F T)
    (code : GhCapturedTree C R Γ T)
    (has : ∃ x, Tp_projection_d (pairs C) w w Q F T x) :
    ∃ x, RealCapture D R Γ x ∧ Tp_projection_d (pairs C) w w Q F T x := by
  obtain ⟨A,S,hA,s,t,rfl⟩ := code
  let H := relativeHOD D s.transitive
  let ZH := relativeHOD_zfc D s.transitive
  let W := ZFC.models_zf_l ZH
  let I := kp_pair_l (ZF.modelsKP W)
  let j := relativeHOD_inner D s.transitive
  let e : FullMap H V := ⟨fun a => a.val.val,j.inj,j.full⟩
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  have hv' := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP D) hv
  obtain rfl : e.map v = w := hv'.eq_l D.1 hw
  obtain ⟨l,rfl⟩ := j.ord κ ord
  obtain ⟨q,qp⟩ := ZF.exists_cartesianProduct W I v l
  have qp' : V.IsCartesianProduct (pairs C) (e.map q) (e.map v) (e.map l) :=
    image_product_l e.map e.inj e.full qp
  obtain rfl : e.map q = Q := D.1.eq_of_same_members _ _ (fun a => (qp' a).trans (prod a).symm)
  obtain ⟨f,ff⟩ := ZF.fseq_space_exists_l I W hv q
  have ff' := image_fseq_l W D e.map e.inj e.full hv hv' ff
  obtain rfl : e.map f = F := D.1.eq_of_same_members _ _ (fun a => (ff' a).trans (fs a).symm)
  have ti : Tree_d (M := H) f t := by
    let ρ : Env H 3 := ⟨fun i => [v,q,t].get i,fun _ => v⟩
    apply (mh_tree_iff_l W hv ff).mp
    apply (mh_tree_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
    apply (delta0_image_l e.map e.inj e.full
      (mh_tree_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).mpr
    exact (mh_tree_sat_l D.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)).mpr
      ((mh_tree_iff_l D hv' ff').mpr tree)
  have dc := ZFC.dc_l I ZH hv
  have ex : ∃ p, H.IsSetFunctionFromTo I p v q ∧ Branch_d (M := H) f t p := by
    apply Classical.byContradiction
    intro no
    obtain ⟨a,B,rank⟩ := tree_rank_l W hv dc ff ti (fun p fp br => no ⟨p,fp,br⟩)
    let ρ : Env H 5 := ⟨fun i => [v,q,t,a,B].get i,fun _ => v⟩
    have rk : Cg_rank_d (M := V) (e.map v) (e.map q) (e.map t) (e.map a) (e.map B) := by
      apply (cg_rank0_sat_l (ZF.modelsKP D) (image_env_l e.map ρ)
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
      apply (delta0_image_l e.map e.inj e.full (cg_rank0_delta_l
        (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).mp
      exact (cg_rank0_sat_l (ZF.modelsKP W) ρ (.bound 0) (.bound 1)
        (.bound 2) (.bound 3) (.bound 4)).mpr rank
    obtain ⟨_,p,fp,br,_⟩ := has
    exact Cg_rank_d.no_branch_l D hv' ff' tree rk fp br
  obtain ⟨p,fp,br⟩ := ex
  obtain ⟨b,left⟩ := tp_left_l I W qp
  obtain ⟨x,_,recode⟩ := ZF.fseq_compose_l I W left.1 fp
  have hit : Tp_projection_d I v v q f t x := ⟨p,fp,br,(left.projection_l I W fp).mp recode⟩
  exact ⟨e.map x,⟨A,S,hA,s,x,rfl⟩,(projection_trace_of_inner_tree W D e hv dc ff ff' ti).mp hit⟩

#print axioms gh_captured_projection
end UltimateL.Intro.RankMarker
