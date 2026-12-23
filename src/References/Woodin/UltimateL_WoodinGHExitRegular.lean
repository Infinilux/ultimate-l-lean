import UltimateL_WoodinGHExitBound

/-! An internal regularity argument for the least failed union. -/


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

include real ad dc th ok small bad in
theorem gh_exit_limit : M.IsLimitOrdinal κ := by
  obtain ⟨⟨_,_,fn⟩,_⟩ := gh_exit_package Z real ad dc th ok small bad
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨i,ik,_⟩ := fn.1.2.2 z zw
  refine ⟨ok,⟨i,ik⟩,?_⟩
  intro j jk
  apply Classical.byContradiction
  intro no
  apply bad
  intro W each A law
  apply gh_presented_of_pc Z real (fun x xa => ((law x).mp xa).1)
  refine gh_pc_congr Z (gh_pc_exit_segment Z real ad dc th ok small each jk) ?_
  intro x xf
  refine Iff.trans ?_ ((law x).trans (and_iff_right
    ((real.2 x).mpr (fn0_function_l K xf)))).symm
  refine exists_congr fun a => and_congr ⟨?_,?_⟩ Iff.rfl
  · exact fun cmp => cmp.elim (fun e => ok.transitive j jk a e) (fun e => e.symm ▸ jk)
  intro ak
  rcases KP.ordinal_trichotomy_l K (ok.mem ak) (ok.mem jk) with e|aj|ja
  · exact .inr e
  · exact .inl aj
  exact (no ⟨a,ak,ja⟩).elim

include real ad dc th ok small bad in
theorem gh_exit_regular : M.IsRegularCardinal J κ := by
  obtain ⟨big,_⟩ := gh_exit_package Z real ad dc th ok small bad
  have lim := gh_exit_limit Z real ad dc th ok small bad
  refine ⟨big.1,lim.hasCofinalOrdinalSequence_self Z J,?_⟩
  rintro g ⟨f,cf⟩
  rcases KP.ordinal_trichotomy_l K ok cf.2.1.1.1.1 with e | kg | gk
  · exact .inl e
  · exact .inr kg
  obtain ⟨l,lk,bd⟩ := gh_exit_short_bound Z real ad dc th ok small bad gk cf.isSetFunctionFromTo
  obtain ⟨X,ran,un⟩ := cf.2.2.1.2.2
  obtain ⟨v,vx,lv⟩ := (un l).mp lk
  obtain ⟨i,iv⟩ := (ran v).mp vx
  exact (KP.mem_irrefl_d K l ((ok.mem lk).transitive v (bd i v iv) l lv)).elim

#print axioms gh_exit_limit
#print axioms gh_exit_regular
end UltimateL.Intro.RankMarker
