import UltimateL_WoodinGHParameterBridge
import UltimateL_WoodinGHSteelTrangRealHull
import UltimateL_WoodinGHNativeJensenZero

/-! Identifying the real sets of the transitive union. The converse only calls for a presentation of one edge code. The carrier need not contain all reals. -/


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

variable (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
variable (un : GhSCSUniverse Z w R f g U)

include real idx ad dc th un in
theorem gh_scs_contains_presented (er : M.MemberSubset E R) (pres : GhPresented Z w R θ E) :
    M.mem E U := by
  obtain ⟨S,t⟩ := seed_exists Z E R
  obtain ⟨_,_,_,_,native⟩ := gh_presented_relative_jensen_zero Z real ad dc th idx er t pres
  have carrier := gh_steel_trang_carrier_of_native Z real ad dc th idx native
  obtain ⟨p,hp,tc⟩ := t
  exact (gh_parameter_union_iff Z real idx un E).mpr
    ⟨S,tc.1 p tc.2.1 E ((hp E).mpr (.inl rfl)),carrier⟩

include real idx ad dc th un in
theorem gh_scs_column (er : M.MemberSubset E R) (eu : M.mem E U) :
    ∃ B, GhTwoSuslin Z w R B ∧ (GhPresented Z w R θ B → GhPresented Z w R θ E) := by
  obtain ⟨T,et,P,F,D,B,wc,_,trees,edge,read,_⟩ := (gh_parameter_union_iff Z real idx un E).mp eu
  obtain ⟨e,_,en⟩ := wc.onto E et
  exact ⟨B,trees,fun pres =>
    gh_presented_supported_column Z real ad dc th idx wc (wc.transitive E et)
      edge read trees.1 pres er en⟩

include real idx ad dc th un in
theorem gh_scs_real_sets
    (martin : ∀ B, GhTwoSuslin Z w R B → GhPresented Z w R θ B)
    (er : M.MemberSubset E R) : M.mem E U ↔ GhPresented Z w R θ E := by
  constructor
  · intro eu
    obtain ⟨B,t,move⟩ := gh_scs_column Z real idx ad dc th un er eu
    exact move (martin B t)
  exact gh_scs_contains_presented Z real idx ad dc th un er

theorem gh_scs_failed_column (gap : GhIndexedGap Z w R θ I x f g)
    (un : GhSCSUniverse Z w R f g U) (eu : M.mem E U) (er : M.MemberSubset E R)
    (pass : GhFixedGoal (M:=M) x f g E R) :
    ∃ B, GhTwoSuslin Z w R B ∧ ¬ GhPresented Z w R θ B := by
  obtain ⟨B,s,move⟩ := gh_scs_column Z gap.real gap.idx gap.ad gap.dc gap.theta un er eu
  exact ⟨B,s,fun p => gap.miss ⟨decode,decode_closed,E,pass,move p⟩⟩

#print axioms gh_scs_contains_presented
#print axioms gh_scs_column
#print axioms gh_scs_real_sets
#print axioms gh_scs_failed_column
end UltimateL.Intro.RankMarker
