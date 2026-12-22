import UltimateL_WoodinGHPrincipalSystems
import UltimateL_WoodinHCGuardTrack
import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection

/-! A genuine closed negative section yields the precise measuring
system demanded by GhColumnSystems. The second coordinate is the
single constant zero function, and every parameter is kept fixed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include Z in
private theorem gh_closed_zip_left {w p x b q : M.Domain}
    (xf : Fn0_d w w x) (bf : Fn0_d w p b) (zip : Td_zip_d x b q) :
    M.IsLeftFunctionProjection J x q w w := by
  refine ⟨fn0_function_l K xf,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨c,_,ic⟩ := bf.2.1 i (xf.bound_l ia).1
    obtain ⟨u,pair⟩ := (J).total a c
    exact ⟨u,c,(zip i u).mpr ⟨a,c,ia,ic,pair⟩,pair⟩
  · rintro ⟨u,c,iu,ac⟩
    obtain ⟨a',c',ia,_,pair⟩ := (zip i u).mp iu
    exact (kpair_injective_l M pair ac).1 ▸ ia

set_option maxHeartbeats 600000 in
theorem gh_closed_negative_systems (d : RankCut W) {w : H.Domain}
    (hw : H.IsOmega w) {A T : M.Domain} (words : Fseq_space_d J w.val w.val A)
    (tree : Tree_d A T) (ot : Od_d T) {query : M.Domain → Prop}
    (closed : ∀ x, Fn0_d w.val w.val x → (Branch_d A T x ↔ ¬ query x)) :
    GhNegativeSystems Z d w query := by
  let K₀ := ZF.modelsKP W
  let e := ghHodIncl Z
  have hwo := image_omega_kp_l e.map e.inj e.full W K hw
  obtain ⟨p,z,hz,ps⟩ := KP.exists_ordinalOne K₀
  have zp : H.mem z p := (ps z).mpr (.inr fun _ => Iff.rfl)
  have yes (a : H.Domain) (ap : H.mem a p) : a = z :=
    ((ps a).mp ap).elim (fun az => (hz a az).elim) (fun eq => W.1.eq_of_same_members a z eq)
  have sng (a : M.Domain) (h : M.mem a p.val) : a = z.val := by
    obtain ⟨c,cp,rfl⟩ := (e.full p a).mp h
    exact congrArg Subtype.val (yes c cp)
  have oz : H.IsOrdinal z := KP.ordinal_of_transitive_l K₀
    (fun a az _ _ => (hz a az).elim) (fun a az => (hz a az).elim)
  have ord := (KP.kp_ord_image_l K₀ K e.map e.inj e.full).mp
    (KP.ordinal_of_transitive_l K₀
      (show H.TransitiveSet p from fun a ap c ca => (hz c (yes a ap ▸ ca)).elim)
      (fun a ap => yes a ap ▸ oz))
  obtain ⟨b,bf,_⟩ := fn0_constant_l K₀ (A := w) zp
  have bfo : Fn0_d w.val p.val b.val := (rq_fn_image_l W Z e.map e.inj e.full w p b).mp bf
  obtain ⟨Q,pair⟩ := ZF.exists_cartesianProduct W I w p
  obtain ⟨G,space⟩ := ZF.fseq_space_exists_l I W hw Q
  obtain ⟨f,fo⟩ := tp_left_l I W pair
  have cp := image_product_l (hEN := Z.1) (hPN := KP.exists_pair K) e.map e.inj e.full pair
  have fs := image_fseq_l W Z e.map e.inj e.full hw hwo space
  have left := fo.image_l W Z e.map e.inj e.full
  obtain ⟨S,pull⟩ := tr_pull_exists_l J Z f.val G.val T
  have st := pull.tree_l J Z left.1 fs words tree
  have os := od_hc_guard_pull Z pull (hod_od_l f.property) (hod_od_l G.property) ot
  have law (x) (xf : Fn0_d w.val w.val x) :
      Tp_projection_d J w.val w.val Q.val G.val S x ↔ Branch_d A T x := by
    constructor
    · rintro ⟨q,qf,qb,lp⟩
      exact (pull.branch_l J Z hwo left.1 fs words qf ((left.projection_l J Z qf).mpr lp)).mp qb
    · intro xb
      obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z cp xf bfo
      have fn := fn0_function_l K qf
      have lp := gh_closed_zip_left Z xf bfo zip
      have qb := (pull.branch_l J Z hwo left.1 fs words fn ((left.projection_l J Z fn).mpr lp)).mpr xb
      exact ⟨q,fn,qb,lp⟩
  refine gh_negative_systems_of_fixed_witness Z d hw ord bfo (hod_od_l b.property) cp fs st os
    (fun x xf => (law x xf).trans (closed x xf)) ?_
  intro x xf hit
  obtain ⟨r,q,rf,qf,zp',qb⟩ := (tp_zip_branch_l Z cp xf).mp hit
  have eq : r = b.val := (fn0_function_l K rf).1.1.eq_of_pairMember_iff Z.1
    (fn0_function_l K bfo).1.1 fun i a => ⟨fun ia => by
      obtain ⟨c,cp',ic⟩ := bfo.2.1 i (rf.bound_l ia).1
      exact ((sng a (rf.bound_l ia).2).trans (sng c cp').symm).symm ▸ ic,
      fun ia => by
        obtain ⟨c,cp',ic⟩ := rf.2.1 i (bfo.bound_l ia).1
        exact ((sng a (bfo.bound_l ia).2).trans (sng c cp').symm).symm ▸ ic⟩
  exact ⟨q,qf,qb,eq ▸ zp'⟩

/-- Interface specialized to the actual graph query, not a surrogate
predicate: the only descriptive input is a closed negative section. -/
theorem gh_column_systems_of_closed_complement (d : RankCut W) {w : H.Domain} (hw : H.IsOmega w)
    {R P b Y F B G T : M.Domain} (real : Baire_d J w.val R)
    (choice : Rcc_d J w.val R) (all : M.MemberSubset R Y)
    (wf : Wc_map_d R P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F → (Rd_entry_d a b P ↔ M.mem x y))
    (bb : Rd_entry_d b B F) (space : Fseq_space_d J w.val w.val G)
    (tree : Tree_d G T) (od : Od_d T)
    (closed : ∀ x, Fn0_d w.val w.val x → (Branch_d G T x ↔ ¬ M.mem x B)) :
    GhNegativeSystems Z d w (GhColumnQuery Z w.val R P b) := by
  refine gh_closed_negative_systems Z d hw space tree od (fun x xf => ?_)
  have xr := (real.2 x).mpr (fn0_function_l K xf)
  exact (closed x xf).trans (not_congr (gh_column_query_iff Z real choice all wf edge bb xr).symm)

#print axioms gh_closed_negative_systems
#print axioms gh_column_systems_of_closed_complement
end UltimateL.Intro.RankMarker
