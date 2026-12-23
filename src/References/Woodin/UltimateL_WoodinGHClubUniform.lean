import UltimateL_WoodinGHClubBounds

/-! Uniform support for every parameter in a whole Jensen layer. The outer
regularity bound is taken over earlier ordinals, never over those parameters. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative

variable {S κ B C T F X Y a b w : M.Domain}
local_alias "P₀" => ZF.models_kpi_l Z

variable (φ : S1_binary 1)

set_predicate GhClubFit / ghClubFit_m (S B i j) in M using φ :=
  ⟪∃ D, Relative.ja_value_sat_l(S,j,D) ∧ ∀ T ∈ B, ∃ y, ∃ W ∈ D,
    Formula.satisfies_isTransitive_iff(W) ∧ y ∈ W ∧
    S1_binary.matrix_anchor_l(constₛ(1,T),i,y,W,T)⟫

set_predicate GhClubGood / ghClubGood_m (S κ B i) in M using φ :=
  ⟪∃ j ∈ κ, GhClubFit(S,B,i,j)⟫

def GhClubSpreads (S κ : M.Domain) : Prop :=
  ∀ b, M.mem b κ → ∀ B, Relative.Ja_value_d S b B →
    ∃ d, M.mem d κ ∧ ∃ D, Relative.Ja_value_d S d D ∧
      ∀ T, M.mem T B → ∀ F, M.mem F B → ∃ y, Si_cert_d D φ (ja_env_l T) F y

variable (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S)

include hw wk reg tr in
theorem gh_club_uniform (ak : M.mem a κ) (bk : M.mem b κ) (jb : Relative.Ja_value_d S b B)
    (old : ∀ i, M.mem i a → GhClubGood φ S κ B i) :
    ∃ d, M.mem d κ ∧ ∃ D, Relative.Ja_value_d S d D ∧ M.TransitiveSet D ∧ Rd_closed_d D ∧
      M.mem a D ∧ M.MemberSubset B D ∧
      ∀ T, M.mem T B → ∀ i, M.mem i a → ∃ y, Si_cert_d D φ (ja_env_l T) i y := by
  have ok := reg.isCardinal.1
  obtainₛ G,_rel,graph := ⟪i,j ∈ κ | GhClubFit[φ] (S,B,i,j)⟫ using J
  have total i (ia : M.mem i a) : ∃ j, M.mem j κ ∧ Rd_entry_d i j G := by
    obtain ⟨j,jk,hj⟩ := old i ia
    exact ⟨j,jk,(graph i j).mpr ⟨ok.transitive a ak i ia,jk,hj⟩⟩
  obtain ⟨z,zk,bound⟩ := gh_club_short_choice Z reg ak total
  obtain ⟨p,pk,ap,bp⟩ := gh_max_nat Z ok ak bk
  obtain ⟨d,dk,pd,zd,D,jd,td,rd,sd⟩ := gh_club_larger Z hw wk reg tr pk zk
  have od := ok.mem dk
  have ad : M.mem a d := by
    rcases ok.compare_eq_l Z.1 ak pk with e|h|h
    · exact e.symm ▸ pd
    · exact od.transitive _ pd _ h
    · exact (KP.mem_irrefl_d K p (ap p h)).elim
  have bd : M.MemberSubset b d := fun u ub => od.transitive p pd u (bp u ub)
  refine ⟨d,dk,D,jd,td,rd,sd a ad,ja_mono_l S P₀ bd jb jd,?_⟩
  intro T tb i ia
  obtain ⟨j,jz,ij⟩ := bound i ia
  obtain ⟨_,_,U,ju,hit⟩ := (graph i j).mp ij
  obtain ⟨y,h⟩ := hit T tb
  have sub := ja_mono_l S P₀ (od.transitive j (od.transitive z zd j jz)) ju jd
  exact ⟨y,gh_club_cert_mono sub h⟩

#print axioms gh_club_uniform
end UltimateL.Intro.RankMarker
