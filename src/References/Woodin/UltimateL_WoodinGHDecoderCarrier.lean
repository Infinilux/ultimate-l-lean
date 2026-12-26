import UltimateL_WoodinGHDecoderTask
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
open Pmax InnerModel.Relative
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
/-- A marked solution uniformly dominates every real trace of a member
of the recovered transitive carrier, not just the particular seed. -/
theorem gh_marked_carrier_bound {w R f g x E P : M.Domain}
    (real : Baire_d J w R) (choice : Rcc_d J w R) (idx : Kc_index_d J w f g)
    (code : GhSelectedCode (M := M) w R f g x E P) (mark : GhMarked Z w R f g P) :
    ∃ Y F, Wc_map_d R P Y F ∧ M.mem R Y ∧
      ∀ B, M.mem B Y → Reduces (M := M) w R B E := by
  obtain ⟨_,read,Y,F,A,S,wf,edge,_,seed,_,sy,_⟩ := code
  obtain ⟨p,pair,tc⟩ := seed
  have ry := wf.transitive S sy R (tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl)))
  have allR : M.MemberSubset R Y := wf.transitive R ry
  have fr := (real.2 f).mpr (fn0_function_l (ZF.modelsKP Z) idx.fst)
  obtain ⟨h,m,hit⟩ := gh_pair_map Z real idx fr
  refine ⟨Y,F,wf,ry,?_⟩
  intro B by'
  obtain ⟨b,br,bb⟩ := wf.onto B by'
  obtain ⟨D,sec,red⟩ := gh_pair_section_reduces Z real idx br read
  refine reduces_trans Z real ⟨h,m,?_⟩ red
  intro y yr u _ yu
  exact (gh_marked_reads_real Z real choice allR wf edge mark yr (hit y u yu) bb).symm.trans (sec u).symm

/-- If a proposed code is presented, then every set of reals in its
chosen transitive collapse is presented as well, not just the ground seed. -/
theorem gh_presented_carrier_bound {w R θ I f g x E P : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (space : Fseq_space_d J w w I) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (code : GhSelectedCode (M := M) w R f g x E P) (mark : GhMarked Z w R f g P)
    (pres : GhPresented Z w R θ E) :
    ∃ Y F, Wc_map_d R P Y F ∧ M.mem R Y ∧
      ∀ B, M.mem B Y → M.MemberSubset B R → GhPresented Z w R θ B := by
  obtain ⟨Y,F,wf,ry,bound⟩ := gh_marked_carrier_bound Z real
    (gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc) idx code mark
  refine ⟨Y,F,wf,ry,?_⟩
  intro B by' br
  exact gh_presented_down Z real ad dc th space pres
    ((gh_signed_iff_either_reduces Z real space br).mpr (.inl (bound B by')))

#print axioms gh_marked_carrier_bound
#print axioms gh_presented_carrier_bound

end UltimateL.Intro.RankMarker
