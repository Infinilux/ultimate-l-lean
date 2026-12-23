import UltimateL_WoodinGHBranchCut
import UltimateL_WoodinGHExitBound

/-! The ordinal coordinates of each internal branch are strictly bounded at the first failure of closure. -/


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
variable {δ ν ρ : M.Domain}
    (pair : M.IsCartesianProduct J Q w κ)
    (space : Fseq_space_d J w Q H)
    (tree : Tree_d (M := M) H T)
    (pk : M.mem P κ)

include pair in
set_option maxHeartbeats 1400000 in
theorem gh_branch_ordinal_coordinates (fq : M.IsSetFunctionFromTo J f w Q) :
    ∃ g, M.IsSetFunctionFromTo J g w κ ∧ ∀ i p a j, Rd_entry_d i p f →
      KPair_d M p a j → Rd_entry_d i j g := by
  obtainₛ (point) g,gf,read := ⟪i ∈ w ↦ j ∈ κ | ∃ p, rd_entry0_sat_l(i,p,f) ∧
    ∃ a, kpair0_sat_l(p,a,j)⟫ using J
  case value =>
    intro i iw
    obtain ⟨p,pq,ip⟩ := fq.2.2 i iw
    obtain ⟨a,_,j,jk,key⟩ := (pair p).mp pq
    refine ⟨j,jk,⟨p,ip,a,key⟩,?_⟩
    rintro k ⟨u,iu,b,key'⟩
    obtain rfl := fq.1.2 _ _ _ ip iu
    exact (kpair_injective_l M key key').2
  exact ⟨g,gf,fun i p a j ip key => (read i j).mpr ⟨fq.input_mem_of_pairMember ip,p,ip,a,key⟩⟩

include real ad dc th ok small bad pair in
theorem gh_branch_bound (fq : M.IsSetFunctionFromTo J f w Q) :
    ∃ P, M.mem P κ ∧ ∃ D, M.IsCartesianProduct J D w P ∧ M.IsSetFunctionFromTo J f w D := by
  have wk := gh_exit_uncountable Z real ad dc th ok bad
  obtain ⟨g,gf,right⟩ := gh_branch_ordinal_coordinates Z pair fq
  obtain ⟨P,pk,high⟩ := gh_exit_short_bound Z real ad dc th ok small bad wk gf
  obtain ⟨D,p⟩ := ZF.exists_cartesianProduct Z J w P
  refine ⟨P,pk,D,p,fq.1,fq.2.1,?_⟩
  intro i iw
  obtain ⟨v,vq,iv⟩ := fq.2.2 i iw
  obtain ⟨a,aw,j,_,key⟩ := (pair v).mp vq
  exact ⟨v,(p v).mpr ⟨a,aw,j,high i j (right i v a j iv key),key⟩,iv⟩

include real ad dc th ok small bad pair in
theorem gh_projection_bounded_iff :
    Tp_projection_d J w w Q H T x ↔ ∃ P, M.mem P κ ∧ GhBoundedProjection Z w H T P x := by
  constructor
  · rintro ⟨q,fq,br,left⟩
    obtain ⟨P,pk,D,p,low⟩ := gh_branch_bound Z real ad dc th ok small bad pair fq
    exact ⟨P,pk,D,p,q,low,br,left⟩
  rintro ⟨_,pk,low⟩
  exact gh_bounded_projection_up Z pair (ok.transitive.memberSubset pk) low

#print axioms gh_branch_ordinal_coordinates
#print axioms gh_branch_bound
#print axioms gh_projection_bounded_iff
end UltimateL.Intro.RankMarker
