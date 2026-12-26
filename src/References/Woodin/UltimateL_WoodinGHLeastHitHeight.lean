import UltimateL_WoodinGHWitnessPowerTest

/-! Minimize the rank coordinate of a successful ordinal parameter.
The projection to that coordinate is internal, even if the ambient
ordinals are not externally well founded. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {w R κ A S U Y α X B D F V i T C E q x : M.Domain}
    (real : Baire_d J w R) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (ar : M.MemberSubset A R) (seed : Seed (M:=M) A R S)
    (ju : Ja_d (M:=M) S κ U) (ty : M.TransitiveSet Y) (uy : M.MemberSubset U Y)

variable {p b t H β W : M.Domain} (ry : Rd_closed_d Y) (wy : M.mem w Y)
    (frame : GhCutFrame Z Y w q x α X E)

include real wk reg seed ju ty frame in
theorem gh_hit_code_iff_height : M.mem q κ ↔ M.mem α κ := by
  obtain ⟨z,p,t,e,a,s,_,_,xy,_,_,_,h,k,rank,_,_,sc,os,_,loc,_⟩ := frame
  constructor
  · intro qk
    have tk := (gh_cut_keep_pair Z real.1 wk reg seed.transitive ju qk k).1
    exact (gh_cut_keep_pair Z real.1 wk reg seed.transitive ju tk h).1
  intro ak
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,par,_⟩ := loc
  have small i v (iv : Rd_entry_d i v s) : M.mem v κ := by
    obtain ⟨m,_,_,_,_,ord,_⟩ := os
    have ov := ord.2 i ((ord.1.2.2 i).mpr ⟨v,iv⟩) v iv
    exact reg.isCardinal.1.transitive α ak v
      (rank.ordinal_height_l Z ty xy ov (par.output_mem_of_pairMember iv))
  have zk := (gh_cut_syntax Z real.1 wk reg seed.transitive ju sc).1
  have pk := (gh_cut_sequence Z real.1 wk reg seed.transitive ju small os).1
  have tk := (gh_cut_pair Z real.1 wk reg seed.transitive ju ak zk (gh_pair_cert_ambient Z h)).1
  exact (gh_cut_pair Z real.1 wk reg seed.transitive ju tk pk (gh_pair_cert_ambient Z k)).1

def GhMinimumHit (Y w x q α X E : M.Domain) : Prop :=
  GhCutFrame Z Y w q x α X E ∧
    ∀ p β W H, GhCutFrame Z Y w p x β W H → M.MemberSubset α β

include real ty ry wy in
set_option maxHeartbeats 2000000 in
theorem gh_minimum_hit_exists (root : GhNativeRootDecoder (M:=M) Y x decode) :
    ∃ q α X E, GhMinimumHit Z Y w x q α X E := by
  obtainₛ L,law := ⟪i ∈ Y | ∃ p ∈ Y, GhCutDecodes(Y,p,x) ∧
    ∃ z t b, oc_pair_sat_l(i,z,t) ∧ oc_pair_sat_l(t,b,p)⟫ using J
  have inL p β W H (h : GhCutFrame Z Y w p x β W H) : M.mem β L := by
    have hit := (gh_cut_decodes ty).mpr ((gh_cut_frames Z ty ry real.1 wy).mpr ⟨β,W,H,h⟩)
    obtain ⟨z,b,t,_,_,_,_,_,_,_,_,_,a,c,_⟩ := h
    exact (law β).mpr ⟨a.1,p,c.2.2.1,hit,z,t,b,gh_pair_cert_ambient Z a,gh_pair_cert_ambient Z c⟩
  obtain ⟨p,hit⟩ := (gh_fixed_hit_exists Z ty ry real.1 wy).mp root
  obtain ⟨β,W,H,h⟩ := (gh_cut_frames Z ty ry real.1 wy).mp hit
  obtain ⟨i,il,min⟩ := KP.mem_minimal_exists_d K ⟨β,inL p β W H h⟩
  obtain ⟨_,q,_,dec,z,t,b,a,c⟩ := (law i).mp il
  obtain ⟨α,X,E,hq⟩ := (gh_cut_frames Z ty ry real.1 wy).mp ((gh_cut_decodes ty).mp dec)
  refine ⟨q,α,X,E,hq,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,l,r,rank,_⟩ := hq
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z c (gh_pair_cert_ambient Z r)
  obtain ⟨rfl,_⟩ := oc_pair_injective_l J Z a (gh_pair_cert_ambient Z l)
  intro u j V G hj
  have jl := inL u j V G hj
  obtain ⟨_,_,_,_,_,_,_,_,vy,_,_,_,_,_,rv,_⟩ := hj
  rcases KP.ordinal_trichotomy_l K (rank.ordinal_l xy) (rv.ordinal_l vy) with eq|lt|gt
  · exact eq ▸ fun _ => id
  · exact (rv.ordinal_l vy).transitive.memberSubset lt
  exact (min j jl gt).elim

variable (min : GhMinimumHit Z Y w x q α X E)

include ty min in
theorem gh_minimum_hit_layer (other : GhCutFrame Z Y w p x β W H) :
    X = W ∨ M.mem X W := by
  have le := min.2 p β W H other
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_⟩ := min.1
  obtain ⟨_,_,_,_,_,_,_,_,yy,_,_,_,_,_,rv,_⟩ := other
  rcases KP.ordinal_trichotomy_l K (rank.ordinal_l xy) (rv.ordinal_l yy) with eq|lt|gt
  · subst β
    exact .inl (rank.unique_l Z ty xy yy rv)
  · exact .inr ((rv.compare_l Z ty yy xy rank le).2 lt)
  exact (KP.mem_irrefl_d K β (le β gt)).elim

include ty min in
theorem gh_minimum_hit_iff_low (tu : M.TransitiveSet U) :
    (∃ p β W H, GhCutFrame Z Y w p x β W H ∧ M.mem W U) ↔ M.mem X U := by
  refine ⟨?_,fun h => ⟨q,α,X,E,min.1,h⟩⟩
  rintro ⟨p,β,W,H,other,wu⟩
  rcases gh_minimum_hit_layer Z ty min other with eq|xw
  · exact eq ▸ wu
  exact tu W wu X xw

include real wk reg ar seed ju ty uy ry min in
theorem gh_minimum_hit_criterion :
    (∃ p β W H, GhCutFrame Z Y w p x β W H ∧ M.mem W U) ↔
      M.mem q κ ∧ GhPowerTest (M:=M) Y U α := by
  rw [gh_minimum_hit_iff_low Z ty min (ja_transitive_l S P₀ seed.transitive ju.2),
    gh_hit_code_iff_height Z real wk reg seed ju ty min.1]
  obtain ⟨_,_,_,_,_,_,_,_,xy,_,_,_,_,_,rank,_⟩ := min.1
  exact gh_rank_iff_power_test Z real wk reg ar seed ju ty uy ry xy rank

#print axioms gh_hit_code_iff_height
#print axioms gh_minimum_hit_exists
#print axioms gh_minimum_hit_layer
#print axioms gh_minimum_hit_iff_low
#print axioms gh_minimum_hit_criterion
end UltimateL.Intro.RankMarker
