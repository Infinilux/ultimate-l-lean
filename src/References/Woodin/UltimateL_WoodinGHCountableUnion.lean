import UltimateL_WoodinGHCountableTower

/-! Project the initial digit away. This proves closure under arbitrary internal omega unions without uniform presentations. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (idx : Fseq_space_d J w w I) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (family : ∀ i, M.mem i w → ∀ E, GhIndexCell (M := M) R W i E → GhPresented Z w R θ E)

variable (hw : M.IsOmega w) (tab : Fn0_d w C F)
    (valid : ∀ i A, Rd_entry_d i A F → GhTailComponent (M := M) w I W P i A)

variable (tag : GhTaggedTable (M := M) I z F G)

include real ad dc th in
set_option maxHeartbeats 1700000 in
theorem gh_countable_union : GhUnionClosed Z w R θ w := by
  intro W each A law
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨z,zero,zw⟩ := real.1.1.1
  obtain ⟨P,_,F,pt,fn,cert⟩ := gh_countable_components Z real ad dc th idx each
  obtain ⟨G,tag⟩ := gh_tagged_table Z idx zero zw real.1 fn cert
  have pres := gh_tagged_tower Z idx zero zw real.1 fn cert tag
  obtain ⟨E,test⟩ := gh_accepted_sets Z w R P
  have pc : GhPointclass Z w R θ (fun y => GhAccept (M := M) w P G y) :=
    ⟨E G,⟨P,pt,I,G,idx,pres,test G⟩,fun y yf =>
      (test G y).trans (and_iff_right ((real.2 _).mpr (fn0_function_l K yf)))⟩
  obtain ⟨_,_,_,_,tails⟩ := gh_tail_graphs Z real.1 idx
  have proj := gh_pc_project Z real ad dc th (fun x y xf yf =>
    (gh_tail_guards Z real.1 idx tails xf yf).1) pc
  apply gh_presented_of_pc Z real (fun x h => ((law x).mp h).1)
  apply gh_pc_congr Z proj
  intro x xf
  refine Iff.trans ?_ ((law x).trans
    (and_iff_right ((real.2 _).mpr (fn0_function_l K xf)))).symm
  constructor
  · rintro ⟨y,yf,xy,hit⟩
    obtain ⟨i,iw,zi⟩ := yf.2.1 z zw
    exact ⟨i,iw,(gh_tagged_read Z idx zero zw real.1 fn cert tag xf yf xy zi).mp hit⟩
  rintro ⟨i,iw,ix⟩
  obtain ⟨y,yf,xy,zi⟩ := gh_cons Z real.1 xf zero zw iw
  exact ⟨y,yf,xy,(gh_tagged_read Z idx zero zw real.1 fn cert tag xf yf xy zi).mpr ix⟩

include real ad dc th ok bad in
theorem gh_exit_uncountable : M.mem w κ := by
  rcases KP.ordinal_trichotomy_l K (real.1.isOrdinal K) ok with e|wk|kw
  · exact (bad (e ▸ gh_countable_union Z real ad dc th)).elim
  · exact wk
  have count := gh_countable_union Z real ad dc th
  have sub := (real.1.isOrdinal K).transitive.memberSubset kw
  apply False.elim
  apply bad
  intro W each A law
  obtainₛ T,un := ⟪w ∪ R⟫
  obtainₛ G,_rel,read := ⟪i,x ∈ T | i ∈ κ ∧ rd_entry0_sat_l(i,x,W)⟫ using J
  apply count G
  · intro i iw B col
    by_cases ik : M.mem i κ
    · refine each i ik B fun x => (col x).trans (and_congr_right fun xr => ?_)
      exact ⟨fun a => ((read i x).mp a).2.2.2,
        fun a => (read i x).mpr ⟨(un _).mpr (.inl iw),(un _).mpr (.inr xr),ik,a⟩⟩
    exact gh_presented_empty Z real ad dc th fun x xb =>
      ik ((read _ _).mp ((col x).mp xb).2).2.2.1
  intro x
  refine (law x).trans (and_congr_right fun xr => ⟨?_,?_⟩)
  · rintro ⟨i,ik,ix⟩
    have iw := sub i ik
    exact ⟨i,iw,(read i x).mpr ⟨(un i).mpr (.inl iw),(un x).mpr (.inr xr),ik,ix⟩⟩
  rintro ⟨i,_,ix⟩
  exact ⟨i,((read i x).mp ix).2.2⟩

#print axioms gh_countable_union
#print axioms gh_exit_uncountable
end UltimateL.Intro.RankMarker
