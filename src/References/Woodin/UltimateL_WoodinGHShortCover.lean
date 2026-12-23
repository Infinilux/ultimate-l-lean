import UltimateL_WoodinGHShortNorm
import UltimateL_WoodinGHCountableUnion
import UltimateL_WoodinGHLocalVote

/-! All smaller alphabets at the first failure of union closure have real measure covers, including finite alphabets. -/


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
variable {δ ν ρ : M.Domain} (od' : M.IsOrdinal δ) (dk : M.mem δ κ)
    (closed : GhUnionClosed Z w R θ δ)
    (fiber : ∀ i, M.mem i δ → GhPointclass Z w R θ (fun x => Rd_entry_d x i F))

include real ad dc th in
theorem gh_matrix_of_word_rank (space : Fseq_space_d J w P D)
    (size : M.Equinumerous J D δ) (ord : M.IsOrdinal δ)
    (norm : GhPresentedNorm Z w R θ δ) : GhMatrix Z w R θ P := by
  obtain ⟨F,Y,fn,sur,pres,test⟩ := norm
  obtain ⟨l,r,coord,spl⟩ := gh_coordinates_split Z real
  refine gh_rank_matrix Z real ad dc th ord fn ?_ sur space size
  apply gh_pc_binary Z real ad dc th coord
  refine ⟨Y,pres,fun t tf => ?_⟩
  exact test t ((real.2 t).mpr (fn0_function_l K tf))
    (l t) ((real.2 _).mpr (fn0_function_l K (coord.1.2.2 t tf)))
    (r t) ((real.2 _).mpr (fn0_function_l K (coord.2.1.2.2 t tf))) (spl t tf)

include real ad dc th ok small bad in
theorem gh_exit_short_matrix (pk : M.mem P κ) : GhMatrix Z w R θ P := by
  obtain ⟨card,_,norm,_⟩ := gh_exit_package Z real ad dc th ok small bad
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  obtain ⟨D,space⟩ := ZF.fseq_space_exists_l J Z real.1 P
  obtain ⟨ν,vk,inf,pv,_⟩ := ZF.common_cardinal_l J Z ok wk pk wk
  obtain ⟨δ,H,dk,_,bij⟩ := ZF.small_enumeration_l J Z card.1 vk
    (ZF.fseq_bound_l J Z real.1 inf pv space)
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨i,id',_⟩ := bij.2 z ((space z).mpr ⟨z,zw,fn0_function_l K (gh_empty_word empty P)⟩)
  have eq : M.Equinumerous J δ D := ⟨H,bij⟩
  exact gh_matrix_of_word_rank Z real ad dc th space (eq.symm Z J) (ok.mem dk)
    (gh_short_norm Z real ad dc th ok small dk ⟨i,id'⟩ norm)

include real ad dc th ok small bad in
theorem gh_exit_short_cover (pk : M.mem P κ) :
    GhMeasureCover Z w R P ∧
      ∀ Y, M.MemberSubset Y R → GhOrdinaryProjection Z w P Y → GhPresented Z w R θ Y := by
  have pt := th.1.transitive _ (gh_exit_package Z real ad dc th ok small bad).2.1 _ pk
  have cover := gh_incidence_cover Z real ad dc th pt (gh_exit_short_matrix Z real ad dc th ok small bad pk)
  refine ⟨cover,?_⟩
  rintro Y yr ⟨_,_,_,pair,space,tree,test⟩
  exact gh_wilson_tree Z dc real ad th pt pair space cover yr tree test

#print axioms gh_matrix_of_word_rank
#print axioms gh_exit_short_matrix
#print axioms gh_exit_short_cover
end UltimateL.Intro.RankMarker
