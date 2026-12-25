import UltimateL_WoodinGHCutTapeSyntax
import UltimateL_WoodinGHSlidingCodeTapes
import YesMetaZFC.SetTheory.CumulativeRelativeClosure

/-! Take the unchanged ordinal-code witnesses down to the regular
Jensen cut, then retain them in any target which contains that cut's
members. No rank-space, truth, or Ready conclusion is assumed about
the target. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
theorem gh_sliding_spill_codes {S C L U w κ α z t p q a s : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w κ) (reg : M.IsRegularCardinal J κ)
    (tr : M.TransitiveSet S) (ju : Ja_d S κ C) (sub : M.MemberSubset C L)
    (ak : M.mem α κ) (h : GhPairCert J U α z t) (k : GhPairCert J U t p q)
    (sc : GhSyntaxTape Z U w a z) (os : GhSeqTape Z U w s p)
    (small : ∀ i v, Rd_entry_d i v s → M.mem v κ) :
    M.mem q κ ∧ GhPairCert J L α z t ∧ GhPairCert J L t p q ∧
      GhSyntaxTape Z L w a z ∧ GhSeqTape Z L w s p := by
  obtain ⟨zk,syntaxLow⟩ := gh_cut_syntax Z hw wk reg tr ju sc
  obtain ⟨pk,seq⟩ := gh_cut_sequence Z hw wk reg tr ju small os
  obtain ⟨tk,h'⟩ := gh_cut_pair Z hw wk reg tr ju ak zk (gh_pair_cert_ambient Z h)
  obtain ⟨qk,k'⟩ := gh_cut_pair Z hw wk reg tr ju tk pk (gh_pair_cert_ambient Z k)
  exact ⟨qk,gh_pair_cert_up Z sub h',gh_pair_cert_up Z sub k',
    gh_syntax_tape_up Z sub syntaxLow,gh_seq_tape_up Z sub seq⟩

include Z in
/-- The original sequence has ordinal values in the actual relative
rank. Thus every value is strictly below the original rank coordinate. -/
theorem gh_sliding_spill_small {U X α κ w s p n : M.Domain}
    (tu : M.TransitiveSet U) (xu : M.mem X U) (rank : Vr_d U α X)
    (par : M.IsSetFunctionFromTo J s n X) (os : GhSeqTape Z U w s p)
    (ok : M.IsOrdinal κ) (ak : M.mem α κ) :
    ∀ i v, Rd_entry_d i v s → M.mem v κ := by
  obtain ⟨_,_,_,_,_,ord,_⟩ := os
  intro i v iv
  have ov := ord.2 i ((ord.1.2.2 i).mpr ⟨v,iv⟩) v iv
  exact ok.transitive α ak v (rank.ordinal_height_l Z tu xu ov (par.output_mem_of_pairMember iv))

#print axioms gh_sliding_spill_codes
#print axioms gh_sliding_spill_small
end UltimateL.Intro.RankMarker
