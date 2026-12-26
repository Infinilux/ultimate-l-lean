import UltimateL_WoodinGHDiagonalWord

/-! Close the diagonal tests under limits in the internal model.
A common finite address bound handles the two variable rows even
when their lengths are nonstandard natural numbers. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R E X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax InnerModel.Relative
variable {t q r k v s u m l i o : M.Domain}
variable (hw : M.IsOmega w) (idx : Kc_index_d J w f g)
    (pair : M.IsCartesianProduct J Q w η) (prod : M.IsCartesianProduct J A w Q)
    (fs : Fseq_space_d J w Q F) (hs : Fseq_space_d J w A H)
    (read : ∀ t, M.mem t S ↔ M.mem t H ∧ GhDiagonalWord Z w Q L f g o t)
    (qf : M.IsSetFunctionFromTo J q w A) (qb : Branch_d (M := M) H S q)

include hw idx in
theorem gh_row_prefix_bound (rw : M.mem r w) (nw : M.mem n w)
    (rd : GhRowPrefix Z Q f g q r n s) :
    ∃ b, M.mem b w ∧ ∀ l t, M.MemberSubset b l → M.IsRestrictionOf J t q l →
      GhRowPrefix Z Q f g t r n s := by
  obtain ⟨b,bw,bound⟩ := gh_chart_row_addresses_bounded Z hw idx rw nw
  refine ⟨b,bw,?_⟩
  intro l t bl cut
  refine ⟨rd.1,?_⟩
  intro k v kv
  obtain ⟨i,u,a,iu,ir,ik,uv⟩ := rd.2 k v kv
  have ib := bound k (rd.1.input_mem_of_pairMember kv) i ir ik
  exact ⟨i,u,a,(cut.2 i u).mpr ⟨bl i ib,iu⟩,ir,ik,uv⟩

include hw idx hs read qf qb in
set_option maxHeartbeats 1250000 in
theorem gh_diagonal_word_limit (ow : M.mem o w) : GhDiagonalWord Z w Q L f g o q := by
  constructor
  · rintro r k u a b c ⟨d,y,z,dy,dr,dk,yu⟩ pair ⟨v,x,kv,vc⟩
    let rs := [(d,y),(k,v)]
    have hits : ∀ a ∈ rs, Rd_entry_d a.1 a.2 q := by
      intro a h
      simp [rs] at h
      rcases h with h|h
      · subst a; exact dy
      · subst a; exact kv
    obtain ⟨t,ts,_,seen⟩ := branch_prefix_contains_reads Z hw hs qf qb rs hits
    exact ((read t).mp ts).2.1 r k u a b c ⟨d,y,z,seen (d,y) (by simp [rs]),dr,dk,yu⟩
      pair ⟨v,x,seen (k,v) (by simp [rs]),vc⟩
  intro n nw r rw succ s first m mw t later
  obtain ⟨b,bw,one⟩ := gh_row_prefix_bound Z hw idx ow nw first
  obtain ⟨c,cw,two⟩ := gh_row_prefix_bound Z hw idx rw mw later
  obtain ⟨l,mx⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 (hw.isOrdinal K) bw cw
  have lw := mx.mem bw cw
  have bl : M.MemberSubset b l := mx.left_mem_or_eq.elim
    (fun h => ((hw.isOrdinal K).mem lw).transitive.memberSubset h) (fun e => e ▸ fun _ t => t)
  have cl : M.MemberSubset c l := mx.right_mem_or_eq.elim
    (fun h => ((hw.isOrdinal K).mem lw).transitive.memberSubset h) (fun e => e ▸ fun _ t => t)
  obtain ⟨p,pf,cut,_⟩ := ds_prefix_l J Z hw qf lw
  have ps := qb p ((hs p).mpr ⟨l,lw,pf⟩) ((ds_restrict_iff_l J pf qf.1).mp cut)
  exact ((read p).mp ps).2.2 n nw r rw succ s (one l p bl cut) m mw t (two l p cl cut)

#print axioms gh_row_prefix_bound
#print axioms gh_diagonal_word_limit
end UltimateL.Intro.RankMarker
