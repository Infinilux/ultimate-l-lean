import UltimateL_WoodinGHFiniteTests
import UltimateL_WoodinGHThinLifts
import UltimateL_WoodinGHSmallAlphabet
import UltimateL_WoodinGHCofinalPartition

/-! The input to the flip is just a coherent table. No tree or
homogeneity assumption is required. Its test is joint completeness. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω P Q H I C F κ p W G S x R θ E : M.Domain}
  (hw : M.IsOmega ω) (dc : Dc_d J ω) (index : Fseq_space_d J ω ω I)
  (pair : M.IsCartesianProduct J Q ω P) (space : Fseq_space_d J ω Q H)
  (tab : Fn0_d I C F)
  (rows : ∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
    ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U)

def GhBare (ω θ : M.Domain) (test : M.Domain → Prop) : Prop :=
  ∃ P I C F, M.mem P θ ∧ Fseq_space_d J ω ω I ∧ Od_d F ∧ Fn0_d I C F ∧
    (∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U) ∧
    ∀ x, Fn0_d ω ω x → ∀ N,
      (∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F n U) →
      Td_coherent_tower_d P N ∧ (GhJointThread (M := M) ω P N ↔ test x)

include hw dc pair space rows in
theorem gh_bare_sound {N : M.Domain} (nf : Fn0_d ω C N)
    (xf : Fn0_d ω ω x)
    (read : ∀ n U, Rd_entry_d n U N ↔ M.mem n ω ∧ PrefixMeasureRow_d ω x F n U)
    (coh : Td_coherent_tower_d P N) (joint : GhJointThread (M := M) ω P N)
    (prod : M.IsCartesianProduct J W ω p) (words : Fseq_space_d J ω W G)
    (tree : GhLabelTree (M := M) ω P κ Q H F p W G S) :
    ¬ Tp_projection_d J ω ω W G S x := by
  intro neg
  obtain ⟨t,q,tf,qf,zip,br⟩ := (tp_zip_branch_l Z prod xf).mp neg
  have run := (gh_label_branch Z hw words tree xf tf qf zip).mp br
  refine gh_complete_no_labels Z hw dc nf (fun n U nu => ?_) coh joint tf (κ := κ) ?_
  · obtain ⟨nw,s,sf,_,su⟩ := (read n U).mp nu
    obtain ⟨X,xs,ultra,_⟩ := rows s n U nw sf su
    exact ⟨X,xs,ultra.1⟩
  intro n m U V a c suc nu mv na mc
  obtain ⟨_,s,sf,sx,su⟩ := (read n U).mp nu
  obtain ⟨mw,v,vf,vx,vw⟩ := (read m V).mp mv
  obtain ⟨X,xs,ultra,_⟩ := rows v m V mw vf vw
  refine run n m s v U V a c suc sf sx vf vx su vw na mc ⟨X,ultra.1.2.1,?_⟩
  intro r rx
  have rf := (xs r).mp rx
  obtain ⟨b,bf,z⟩ := td_zip_exists_l Z pair vf rf
  exact ⟨rf,b,(space b).mpr ⟨m,mw,fn0_function_l K bf⟩,bf,z⟩

theorem gh_row_cc {X U : M.Domain} (wk : M.mem ω κ) (u : Maximal_d (ℳ := M) X U)
    (cc : Ed_complete_d κ X U) : Cc_d ω X U := by
  intro f ff
  obtain ⟨D,du,h⟩ := cc ω wk f ff
  obtain ⟨b,bd⟩ := u.2.1 D du
  exact ⟨b,((h b).mp bd).1,fun n B nw nb => ((h b).mp bd).2 n nw B (ff.bound_l nb).2 nb⟩

#print axioms gh_bare_sound
#print axioms gh_row_cc
end UltimateL.Intro.RankMarker
