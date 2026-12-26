import ColumnActualCriterion
import UltimateL_WoodinGHOrdinalTreeTrace
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
include W


private theorem word_bound {w α Q F : N.Domain} (hw : N.IsOmega w)
    (op : N.IsOrdinal α) (prod : N.IsCartesianProduct I Q w α) (fs : Fseq_space_d I w Q F) :
    ∃ τ h, N.IsOrdinal τ ∧ N.IsSetInjectionFromTo I h F τ := by
  have ow := hw.isOrdinal (ZF.modelsKP W)
  have large : ∃ τ, N.IsCardinal I τ ∧ N.mem w τ ∧ N.mem α τ := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP W) ow op with same|wa|aw
    · obtain ⟨τ,ct,wt⟩ := ZF.exists_cardinalAbove W I ow
      exact ⟨τ,ct,wt,same ▸ wt⟩
    · obtain ⟨τ,ct,at'⟩ := ZF.exists_cardinalAbove W I op
      exact ⟨τ,ct,ct.1.transitive α at' w wa,at'⟩
    · obtain ⟨τ,ct,wt⟩ := ZF.exists_cardinalAbove W I ow
      exact ⟨τ,ct,wt,ct.1.transitive w wt α aw⟩
  obtain ⟨τ,ct,wt,at'⟩ := large
  have inf : N.IsInfiniteCardinal I w τ :=
    ⟨ct,ZF.exists_inclusionInjection W I (ct.1.transitive.memberSubset wt)⟩
  obtain ⟨h,inj⟩ := ZF.fseq_bound_l I W hw inf (ZF.infinite_product_l I W hw inf inf.2
    (ZF.exists_inclusionInjection W I (ct.1.transitive.memberSubset at')) prod) fs
  exact ⟨τ,h,ct.1,inj⟩
include Z in
private theorem rankImage {w Q T a f : N.Domain} :
    Cg_rank_d (M := N) w Q T a f ↔
      Cg_rank_d (M := M) (e.map w) (e.map Q) (e.map T) (e.map a) (e.map f) := by
  let ρ : Env N 5 := ⟨fun i => [w,Q,T,a,f].get i, fun _ => w⟩
  exact (cg_rank0_sat_l (ZF.modelsKP W) ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (cg_rank0_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
      (cg_rank0_sat_l (ZF.modelsKP Z) (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

include Z in
private theorem branchImage {w Q T x f : N.Domain} :
    Mh_branch_d (M := N) w Q T x f ↔
      Mh_branch_d (M := M) (e.map w) (e.map Q) (e.map T) (e.map x) (e.map f) := by
  let ρ : Env N 5 := ⟨fun i => [w,Q,T,x,f].get i, fun _ => w⟩
  exact (mh_branch_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).symm.trans
    ((delta0_image_l e.map e.inj e.full (mh_branch_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)) ρ).trans
      (mh_branch_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)))

include Z in
private theorem treeImage {w Q T : N.Domain} :
    Mh_tree_d (M := N) w Q T ↔
      Mh_tree_d (M := M) (e.map w) (e.map Q) (e.map T) := by
  let ρ : Env N 3 := ⟨fun i => [w,Q,T].get i, fun _ => w⟩
  exact (mh_tree_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e.map e.inj e.full (mh_tree_delta_l (.bound 0) (.bound 1) (.bound 2)) ρ).trans
      (mh_tree_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2)))


include Z in
theorem wellordered_branch_reflect {w α Q F T : N.Domain}
    (hw : N.IsOmega w) (ord : N.IsOrdinal α) (pq : N.IsCartesianProduct I Q w α)
    (fs : Fseq_space_d I w Q F) (tr : Tree_d F T)
    (path : ∃ b, M.IsSetFunctionFromTo J b (e.map w) (e.map Q) ∧ Branch_d (e.map F) (e.map T) b) :
    ∃ b, N.IsSetFunctionFromTo I b w Q ∧ Branch_d F T b := by
  apply Classical.byContradiction
  intro no
  obtain ⟨τ,h,ot,inj⟩ := word_bound W hw ord pq fs
  obtain ⟨a,r,rank,_⟩ := gh_wellordered_tree_rank W hw ot inj fs tr
    (fun b bf bb=>no ⟨b,bf,bb⟩)
  have hw' := image_omega_kp_l e.map e.inj e.full W (ZF.modelsKP Z) hw
  have fs' := image_fseq_l W Z e.map e.inj e.full hw hw' fs
  have tr' := (mh_tree_iff_l Z hw' fs').mp ((treeImage W Z e).mp ((mh_tree_iff_l W hw fs).mpr tr))
  obtain ⟨b,bf,bb⟩ := path
  exact Cg_rank_d.no_branch_l Z hw' fs' tr' ((rankImage W Z e).mp rank) bf bb
#print axioms wellordered_branch_reflect
end UltimateL.RouteCol
