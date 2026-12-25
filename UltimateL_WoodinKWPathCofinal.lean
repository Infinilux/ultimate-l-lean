import UltimateL_WoodinKWPathHeight

/-! Every genuine finite prefix is old, and on every sufficiently
late row every representative gives an old HOD ω₂ between the specified
old countable ordinal and old ω₁. No choice of a sequence of real
representatives or of countable enumerations in the exterior is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
open Internal FilterZF
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w D U S E P O : M.Domain} (f : GhKWFrame Z w D U S E P O)
set_option maxHeartbeats 2600000

open LargeCardinal Pmax
variable {G : M.Domain → Prop} (gen : Generic_d M P O P G)
variable {R Y Ω : M.Domain} (real : Baire_d J w R)
    (dom : GhKWDegrees Y R D) (cones : GhKWMartin Y R D U)

def GhKWPathPrefix (G : M.Domain → Prop) (D i s : M.Domain) : Prop :=
  Fn0_d i D s ∧ ∀ k y, Rd_entry_d k y s ↔ M.mem k i ∧ GhKWPathRow (M:=M) G k y

include f gen in
theorem gh_kw_path_prefix {i d : M.Domain} (row : GhKWPathRow (M:=M) G i d) :
    ∃ s, M.mem s S ∧ GhKWPathPrefix (M:=M) G D i s := by
  have iw := (gh_kw_path_domain Z f gen row).1
  obtain ⟨p,pg,t,F,pair,id'⟩ := row
  obtain ⟨u,us,H,_,uu⟩ := (f.cond p).mp (gen.proper p pg).1
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair uu
  obtain ⟨n,nw,fn⟩ := (f.word t).mp us
  obtain ⟨s,cut⟩ := ZF.exists_restriction Z J t i
  have sub := ((f.omega.isOrdinal K).mem nw).transitive.memberSubset (fn.input_mem_of_pairMember id')
  have sf := cut.isSetFunctionFromTo fn sub
  refine ⟨s,(f.word s).mpr ⟨i,iw,sf⟩,fn0_of_function_l K sf,fun k y => (cut.2 k y).trans ?_⟩
  constructor
  · rintro ⟨ki,kt⟩
    exact ⟨ki,p,pg,t,F,pair,kt⟩
  · rintro ⟨ki,ky⟩
    obtain ⟨z,_,kz⟩ := fn.2.2 k (sub _ ki)
    have yz := gh_kw_path_unique Z f gen ky (d:=z) ⟨p,pg,t,F,pair,kz⟩
    exact ⟨ki,yz.symm ▸ kz⟩

include f gen real dom cones in
theorem gh_kw_cofinal_height (ad : AD_d J) (dc : Dc_d J w)
    (one : M.IsHartogsNumber J Ω w) {α : M.Domain} (low : M.mem α Ω) :
    ∃ n, M.mem n w ∧ ∀ i, M.mem i w → ¬ M.mem i n →
      ∃ d s, GhKWPathRow (M:=M) G i d ∧ M.mem s S ∧ GhKWPathPrefix (M:=M) G D i s ∧
        (∃ x, M.mem x d) ∧ ∀ x, M.mem x d → ∀ q, Ob_d q Y → Ob_d q x →
          ∃ δ, GhKWOmegaTwo Z q δ ∧ M.mem α δ ∧ M.mem δ Ω := by
  have oa := one.1.mem low
  have hc := (gh_kw_hc_ordinal Z real.1 oa).mpr ((one.2 α oa).mp low)
  obtain ⟨n,nw,tail⟩ := gh_kw_path_all_hc Z f real gen dom cones hc
  refine ⟨n,nw,fun i iw ni => ?_⟩
  obtain ⟨p,pg,t,F,d,pair,id'⟩ := gh_kw_generic_coordinate Z f gen iw
  have row : GhKWPathRow (M:=M) G i d := ⟨p,pg,t,F,pair,id'⟩
  obtain ⟨s,ss,pref⟩ := gh_kw_path_prefix Z f gen row
  obtain ⟨ne,all⟩ := tail i d row ni
  refine ⟨d,s,row,ss,pref,ne,fun x xd q yq xq => ?_⟩
  obtain ⟨δ,h,_⟩ := gh_kw_height_total Z q
  exact ⟨δ,h,gh_kw_height_lower Z oa h (all x xd q yq xq),gh_kw_height_upper Z real ad dc one h⟩

include Z in
theorem gh_kw_history_arguments {q p s x : M.Domain}
    (ps : KPair_d M p Y s) (qx : KPair_d M q p x) : Ob_d q Y ∧ Ob_d q x := by
  obtain ⟨pt,xt⟩ := ob_pair_components_l Z q (ob_parameter_l Z q) qx
  exact ⟨(ob_pair_components_l Z q pt ps).1,xt⟩

#print axioms gh_kw_path_prefix
#print axioms gh_kw_cofinal_height
#print axioms gh_kw_history_arguments
end UltimateL.Intro.RankMarker
