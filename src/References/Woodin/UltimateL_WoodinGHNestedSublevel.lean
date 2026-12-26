import UltimateL_WoodinGHNestedReady
import UltimateL_WoodinGHSignedExitUnion
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q w a d e z κ m n : M.Domain}

/- The same-index sublayer on a carried seed is genuinely ready.
All recursion witnesses are rebuilt below that cut for the *new*
seed. Neither KP in the top carrier nor downward absoluteness of
native Σ₁ existence is being used. -/
variable {R I x q : M.Domain}

include Z in
theorem gh_nested_target_carried (hw : M.IsOmega w) (lim : M.IsLimitOrdinal β)
    (lev : Ja_d (M:=M) S β U) (tu : M.TransitiveSet U)
    (ord : ∀ i, M.mem i β ↔ M.mem i U ∧ M.IsOrdinal i)
    (cross : LimitCrossValues_d β U) (tr : M.TransitiveSet T)
    (tu' : M.mem T U) (wb : M.mem w b) (bk : M.mem b β) :
    ∃ z, M.mem z β ∧ GhNestedTarget (M:=M) T b z := by
  obtain ⟨B,bu,jb⟩ := cross T tu' b bk
  have tb := ja_transitive_l T P₀ tr jb
  have total i (ik : M.mem i β) := gh_nested_height_ready Z tb lim lev tu ord cross bu ik
  obtain ⟨p,pk,hp⟩ := total b bk
  obtain ⟨z,zk,hz⟩ := total p pk
  have ob := lim.1.mem bk
  have op := lim.1.mem pk
  have bz := gh_nested_height_base Z tb ob (ja_ordinal_subset_l P₀ tr ob jb) op hz
  exact ⟨z,zk,bz,B,jb,(fun y yb oy => gh_nested_height_base Z tb oy (tb y yb) op hz),
    fun i ib => gh_nested_run_below Z tb ob ib hp hz (gh_nested_run Z hw tr lim wb bk jb total ib)⟩

variable (real : Baire_d J w R) (seed : Seed (M:=M) A R S) (lev : Ja_d (M:=M) S β U)
    (su : M.mem S U) (ready : GhReadyAt (M:=M) S U su)

include real seed lev ready in
theorem gh_nested_sublevel (tr : M.TransitiveSet T) (rt : M.mem R T) (tu' : M.mem T U)
    (jt : Ja_d (M:=M) T β Y) :
    M.MemberSubset Y U ∧ ∃ ty : M.mem T Y, GhReadyAt (M:=M) T Y ty := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  have wk := gh_native_ready_above_omega Z real seed lev tu su ready
  obtain ⟨lim,ord⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su
    (fun i ik => ((ord i).mp ik).1) ready.2.1
  refine ⟨ja_limit_subset_of_cross_value Z lim tu tu' cross jt,
    gh_nested_values Z lim jt ?_ tr real wk rt⟩
  intro i ik
  obtain ⟨b,bk,wb,ib,_⟩ := gh_nested_larger Z lim tr wk ik
  obtain ⟨z,zk,target⟩ := gh_nested_target_carried Z real.1 lim lev tu ord cross tr tu' wb bk
  exact ⟨z,zk,gh_nested_target_down Z (lim.1.mem bk) (lim.1.mem zk) ib target⟩

include real seed lev ready in
theorem gh_nested_real_seed (br : M.MemberSubset B R) (bu : M.mem B U)
    (v : Seed (M:=M) B R T) (jt : Ja_d (M:=M) T β Y) :
    M.MemberSubset Y U ∧ ∃ ty : M.mem T Y, GhReadyAt (M:=M) T Y ty := by
  have tu := ja_transitive_l S P₀ seed.transitive lev.2
  have lim := (gh_native_jensen_ready_height Z lev tu su ready).1
  have ru := plain_jensen_limit_rud Z lim lev
  have rU : M.mem R U := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tu p (tu S su p ps) R ((pr R).mpr (.inr rfl))
  obtain ⟨D,du,_,tc⟩ := gh_rud_closed_real_core Z real ru rU
  obtain ⟨T',tv,copy⟩ := gh_rud_closed_real_seed Z ru tc rU bu du br
  obtain rfl := v.unique Z copy
  have rt : M.mem R T := by
    obtain ⟨p,pr,t,pt,_⟩ := v
    exact t p pt R ((pr R).mpr (.inr rfl))
  exact gh_nested_sublevel Z real seed lev su ready v.transitive rt tv jt

include real seed lev ready in
theorem gh_nested_signed_seed (finite : Fseq_space_d J w w I)
    (br : M.MemberSubset B R) (au : M.mem H U) (red : GhSignedReducible Z R I B H)
    (v : Seed (M:=M) B R T) (jt : Ja_d (M:=M) T β Y) :
    M.MemberSubset Y U ∧ ∃ ty : M.mem T Y, GhReadyAt (M:=M) T Y ty :=
  gh_nested_real_seed Z real seed lev su ready br
    (gh_ready_under_signed_map Z real finite seed (ja_transitive_l S P₀ seed.transitive lev.2)
      su ready au br red) v jt

include real seed lev ready in
theorem gh_nested_same_layer (ar : M.MemberSubset A R) (br : M.MemberSubset B R)
    (bu : M.mem B U) (v : Seed (M:=M) B R T) (jt : Ja_d (M:=M) T β Y)
    (ay : M.mem A Y) :
    U = Y ∧ ∃ ty : M.mem T Y, GhReadyAt (M:=M) T Y ty := by
  obtain ⟨yu,ty,good⟩ := gh_nested_real_seed Z real seed lev su ready br bu v jt
  obtain ⟨uy,_⟩ := gh_nested_real_seed Z real v jt ty good ar ay seed lev
  exact ⟨Z.1.eq_of_same_members _ _ (fun t => ⟨uy t,yu t⟩),ty,good⟩

#print axioms gh_nested_target_carried
#print axioms gh_nested_sublevel
#print axioms gh_nested_real_seed
#print axioms gh_nested_signed_seed
#print axioms gh_nested_same_layer
end UltimateL.Intro.RankMarker
