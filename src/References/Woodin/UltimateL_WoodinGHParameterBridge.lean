import UltimateL_WoodinGHParameterUniverseLaw
import UltimateL_WoodinGHSteelTrangParameterCarrier

/-! The literal quotient convention and the existing collapsed-carrier convention give the same family. In particular their unions have the same members, already over ZF. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R X Y T L V A B C D E F G H P Q S a b c d e f g h i j k l m n o p q r s t u v x y z
  a' b' c' x' y' u' v' z' : M.Domain}
variable (hw : M.IsOmega w) (real : Baire_d J w R) (idx : Kc_index_d J w f g)

variable {U W I Ω θ : M.Domain}

include real idx in
set_option maxHeartbeats 3100000 in
theorem gh_parameter_carrier_iff :
    GhSCSQuotient Z w R f g T ↔ GhSteelTrangCarrier Z w R f g T := by
  rw [gh_parameter_quotient_iff Z]
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  constructor
  · rintro ⟨F,D,B,tr,fn,onto,sus,trees,code⟩
    obtain ⟨P,_,wc,edge,graph,_,_⟩ := gh_parameter_graph Z real idx fn tr onto
    refine ⟨P,F,D,B,wc,sus,trees,edge,?_,fun a b c u v au bv ab => (code a b c u v ab au bv).1⟩
    intro a b
    constructor
    · intro ab
      obtain ⟨ar,br,_⟩ := (graph a b).mp ab
      obtain ⟨u,_,au⟩ := fn.2.2 a ar
      obtain ⟨v,_,bv⟩ := fn.2.2 b br
      obtain ⟨c,pair⟩ := gh_codePair_exists Z real.1 idx (rf _ ar) (rf _ br)
      exact ⟨ar,br,c,pair,(code a b c u v pair au bv).2.mpr ((edge a b u v au bv).mp ab)⟩
    rintro ⟨ar,br,c,pair,cb⟩
    obtain ⟨u,_,au⟩ := fn.2.2 a ar
    obtain ⟨v,_,bv⟩ := fn.2.2 b br
    exact (edge a b u v au bv).mpr ((code a b c u v pair au bv).2.mp cb)
  rintro ⟨P,F,D,B,wc,sus,trees,edge,read,eq⟩
  have fn := fn0_function_l K wc.function
  refine ⟨F,D,B,wc.transitive,fn,wc.onto,sus,trees,?_⟩
  intro a b c u v pair au bv
  have ar := fn.input_mem_of_pairMember au
  have br := fn.input_mem_of_pairMember bv
  refine ⟨eq a b c u v au bv pair,?_⟩
  constructor
  · intro cb
    exact (edge a b u v au bv).mp ((read a b).mpr ⟨ar,br,c,pair,cb⟩)
  intro uv
  obtain ⟨_,_,d,pair',db⟩ := (read a b).mp ((edge a b u v au bv).mpr uv)
  exact gh_pair_unique Z idx (rf _ ar) (rf _ br) pair' pair ▸ db

include real idx in
theorem gh_parameter_union_iff (un : GhSCSUniverse Z w R f g U) (H : M.Domain) :
    M.mem H U ↔ ∃ T, M.mem H T ∧ GhSteelTrangCarrier Z w R f g T :=
  (un H).trans (exists_congr fun _ => and_congr Iff.rfl (gh_parameter_carrier_iff Z real idx))

#print axioms gh_parameter_carrier_iff
#print axioms gh_parameter_union_iff
end UltimateL.Intro.RankMarker
