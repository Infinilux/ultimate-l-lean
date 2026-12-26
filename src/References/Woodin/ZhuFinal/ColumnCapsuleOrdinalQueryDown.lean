import ColumnCapsuleOrdinalForbidden
import ColumnFixedShoTreeDown
import YesMetaZFC.SetTheory.Descriptive.Analytic.FiniteQueryImage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "K'" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K'

include Z in
/-- The actual finite-query Shoenfield machine with ordinal as well as
natural values. All query coordinates are read before a finite word
is rejected. The outer model may have new infinite branches but it
has exactly the image of old finite words. -/
theorem fixed_ordinal_query_down {w A : N.Domain}
    (hw : N.IsOmega w) (dc : Dc_d I w) (rules : List (Af_rule N))
    {f : M.Domain} (ff : Fn0_d (e.map w) (e.map A) f)
    (outer : ∀ r∈rules.map (Af_rule.image_m e.map),¬r.reject_d f) :
    ∃g,Fn0_d w A g∧∀r∈rules,¬r.reject_d g := by
  obtain ⟨L,space⟩ := ZF.fseq_space_exists_l I W hw A
  have low s : N.mem s L↔∃n,N.mem n w∧Fn0_d n A s := by
    exact (space s).trans ⟨fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_of_function_l K fn⟩,
      fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_function_l K fn⟩⟩
  let sep : Sep0_schema_d N := Sep_schema_d.bounded_l (ZF.separates_l W)
  obtain ⟨B,bs,read⟩ := af_vp_rules_forbidden_exact_l W.1 sep hw (hw.isOrdinal K) low rules
  obtain ⟨P,ps⟩ := KP.kprod_exists_l K L L
  obtain ⟨T,U,tr,tree,edge⟩ := af_tree_exists_l W.1 sep (ω:=w) (X:=A) (B:=B) ps
  have ow := image_omega_kp_l e.map e.inj e.full W K' hw
  have high := image_fseq_l W Z e.map e.inj e.full hw ow space
  have high' s : M.mem s (e.map L)↔∃n,M.mem n (e.map w)∧Fn0_d n (e.map A) s :=
    (high s).trans ⟨fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_of_function_l K' fn⟩,
      fun ⟨n,nw,fn⟩=>⟨n,nw,fn0_function_l K' fn⟩⟩
  have top := af_forbidden_spec_image_l W.1 Z.1 e.map e.inj e.full bs
  let sep' : Sep0_schema_d M := Sep_schema_d.bounded_l (ZF.separates_l Z)
  have avoid : Af_avoid_d (e.map B) f := (af_vp_rules_avoid_l Z.1 sep' ow (ow.isOrdinal K') high' top ff).mpr outer
  have tr' := (af_tree_image_l W.1 Z.1 I.total e.map e.inj e.full tr edge).1
  have branch : Branch_d (e.map L) (e.map T) f := by
    intro s sl sf
    exact (tr' s).mpr ⟨sl,fun b bb bsub=>avoid b bb (fun p pB=>sf p (bsub p pB))⟩
  obtain ⟨g,gf,gb⟩ := fixed_tree_branch_down W Z e hw dc space tree (fn0_function_l K' ff) branch
  have av : Af_avoid_d B g := by
    intro b bb bg
    have bt := (gb b ((bs b).mp bb).1 bg)
    exact ((tr b).mp bt).2 b bb (fun _ h=>h)
  have fn := fn0_of_function_l K gf
  exact ⟨g,fn,(read g fn).mp av⟩

#print axioms fixed_ordinal_query_down
end UltimateL.RouteCol

