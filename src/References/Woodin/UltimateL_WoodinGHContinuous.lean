import UltimateL_WoodinGHDegree
import UltimateL_SteelCofinalBuild
import YesMetaZFC.SetTheory.Descriptive.Topology.Completion

/-! The GH signed order uses the actual cylinder topology. Match it,
at the same graph and finite-sequence carrier, with the native
coordinate-prefix order used for the Wadge games. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro.Wadge UltimateL.Sealing.Reduction
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
private theorem initial_agree {w R x y n : M.Domain} (real : Baire_d I w R)
    (nw : M.mem n w) (xr : M.mem x R) (yr : M.mem y R)
    (eq : Initial (M := M) n x y) : Senv_agree_d I n x y := by
  intro i a iN
  refine ⟨eq i iN a,fun ia => ?_⟩
  have IW := real.1.transitive K n nw i iN
  obtain ⟨b,_,ib⟩ := ((real.2 x).mp xr).2.2 i IW
  exact (((real.2 y).mp yr).1.2 i b a (eq i iN b ib) ia) ▸ ib

/-- The same set-coded function graph is continuous under either
presentation, also for internally finite nonstandard prefixes. -/
theorem gh_continuous_iff_prefix_map {w R F f : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F) :
    Cont_d I F R f ↔ Map (M := M) w R f := by
  constructor
  · intro cont
    refine ⟨fn0_of_function_l K cont.1,?_⟩
    intro x xr y yr xy i iw
    obtain ⟨n,ni,nw⟩ := real.1.1.2 i iw
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l I Z real.1 ((real.2 y).mp yr) nw
    have sy := (ds_restrict_iff_l I sf ((real.2 y).mp yr).1).mp sr
    obtain ⟨t,tF,tx,cover⟩ := cont.2 x y s xy ((finite s).mpr ⟨n,nw,sf⟩) sy
    obtain ⟨m,mw,tf⟩ := (finite t).mp tF
    refine ⟨m,mw,fun u ur v vr uv near => ?_⟩
    have raw := (ds_restrict_iff_l I tf ((real.2 x).mp xr).1).mpr tx
    have next := (ds_agree_restrict_l I raw).mp (initial_agree Z real mw xr ur near)
    have tu := (ds_restrict_iff_l I tf ((real.2 u).mp ur).1).mp next
    exact match_prefix (Z := Z) sf ((real.2 y).mp yr) sy (cover u v uv tu) ni.predecessor_mem
  · intro map
    have ff := fn0_function_l K map.1
    refine ⟨ff,?_⟩
    intro x y s xy sF sy
    have xr := ff.input_mem_of_pairMember xy
    have yr := ff.output_mem_of_pairMember xy
    obtain ⟨n,nw,sf⟩ := (finite s).mp sF
    obtain ⟨m,mw,mod⟩ := prefix_modulus Z real map xr yr xy n nw
    obtain ⟨t,tf,tr,_⟩ := ds_prefix_l I Z real.1 ((real.2 x).mp xr) mw
    have tx := (ds_restrict_iff_l I tf ((real.2 x).mp xr).1).mp tr
    refine ⟨t,(finite t).mpr ⟨m,mw,tf⟩,tx,?_⟩
    intro u v uv tu
    have ur := ff.input_mem_of_pairMember uv
    have vr := ff.output_mem_of_pairMember uv
    have urt := (ds_restrict_iff_l I tf ((real.2 u).mp ur).1).mpr tu
    have agree := (ds_agree_restrict_l I tr).mpr urt
    have init : Initial (M := M) m x u := fun i hi a => (agree i a hi).mp
    have near := mod u ur v vr uv init
    have sry := (ds_restrict_iff_l I sf ((real.2 y).mp yr).1).mpr sy
    exact (ds_restrict_iff_l I sf ((real.2 v).mp vr).1).mp
      ((ds_agree_restrict_l I sry).mp (initial_agree Z real nw yr vr near))

/-- GhSignedReducible is exactly ordinary reduction or a flip of truth
values, for actual subsets of the common Baire carrier. -/
theorem gh_signed_iff_either_reduces {w R F A B : M.Domain}
    (real : Baire_d I w R) (finite : Fseq_space_d I w w F) (aR : M.MemberSubset A R) :
    GhSignedReducible Z R F A B ↔ EitherReduces (M := M) w R A B := by
  have read {P Q f : M.Domain} (cont : Cont_d I F R f) (sub : M.MemberSubset P R)
      (law : ∀ x, M.mem x R → ∀ y, M.mem y R → Rd_entry_d (M := M) x y f →
        (M.mem x P ↔ M.mem y Q)) : Ip_d I R f Q P := by
    intro x
    constructor
    · intro xp
      obtain ⟨y,yr,xy⟩ := cont.1.2.2 x (sub x xp)
      exact ⟨sub x xp,y,xy,(law x (sub x xp) y yr xy).mp xp⟩
    · rintro ⟨xr,y,xy,yq⟩
      exact (law x xr y (cont.1.output_mem_of_pairMember xy) xy).mpr yq
  constructor
  · rintro (⟨f,cf,ip⟩|⟨B',f,comp,cf,ip⟩)
    · exact .inl ⟨f,(gh_continuous_iff_prefix_map Z real finite).mp cf,
        fun _ _ _ _ xy => ip_mem_l I cf.1 ip xy⟩
    · exact .inr ⟨f,(gh_continuous_iff_prefix_map Z real finite).mp cf,fun x xr y yr xy => by
        have h := (ip_mem_l I cf.1 ip xy).trans ((comp y).trans (and_iff_right yr))
        exact h⟩
  · rintro (⟨f,map,law⟩|⟨f,map,flip⟩)
    · have cf := (gh_continuous_iff_prefix_map Z real finite).mpr map
      exact .inl ⟨f,cf,read cf aR law⟩
    · obtain ⟨B',cmp⟩ := cm_exists_l K R B
      have cf := (gh_continuous_iff_prefix_map Z real finite).mpr map
      exact .inr ⟨B',f,cmp,cf,read cf aR (fun x xr y yr xy =>
        (flip x xr y yr xy).trans ((cmp y).trans (and_iff_right yr)).symm)⟩

#print axioms gh_continuous_iff_prefix_map
#print axioms gh_signed_iff_either_reduces
end UltimateL.Intro.Remark44.Bounded
