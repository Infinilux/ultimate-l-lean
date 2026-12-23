import UltimateL_WoodinGHSectionNamed
import UltimateL_WoodinGHVoteRootCoherence
import UltimateL_WoodinGHOriginalColumn

/-! Recover the original graph without replacing E or its literal marks.
The two inputs of an edge can be arbitrary names in its own collapse. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}
variable {N W' Sx Sy Hy Hx θ I cy cx : M.Domain}

def GhSectionBit (w f g E a b : M.Domain) : Prop :=
  ∃ c, GhCodePair w f g a b c ∧ M.mem c E

structure GhSectionGraph (w R f g E T D : M.Domain) : Prop where
  names : Fn0_d R T D
  onto : M.IsSetSurjectiveOnto J D R T
  literal : GhLiteralAnchors (M:=M) w R f g D
  edge : ∀ a b u v, Rd_entry_d a u D → Rd_entry_d b v D →
    (GhSectionBit (M:=M) w f g E a b ↔ M.mem u v)
  transitive : M.TransitiveSet T
  level : ∃ S β, M.TransitiveSet S ∧ M.IsLimitOrdinal β ∧ Ja_d (M:=M) S β T

include dc in
set_option maxHeartbeats 2500000 in
theorem gh_section_graph (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (xr : M.mem x R) (er : M.MemberSubset E R) (goal : GhFixedGoal (M:=M) x f g E R) :
    ∃ T D q, GhSectionGraph Z w R f g E T D ∧ Rd_closed_d T ∧ M.mem w T ∧
      GhFixedHit (M:=M) T q x := by
  obtain ⟨P,T,D,A,S,wf,read,edges,lit,_,seed,⟨st,ready⟩,root⟩ :=
    (gh_trace_native_decoder_iff Z real dc idx xr er decode decode_closed).mp goal
  obtain ⟨β,lim,lev,_⟩ := gh_ready_limit Z wf.transitive st ready
  have rud := plain_jensen_limit_rud Z lim lev
  have rt : M.mem R T := by
    obtain ⟨p,pr,tc⟩ := seed
    exact wf.transitive S st R (tc.1 p tc.2.1 R ((pr R).mpr (.inr rfl)))
  obtain ⟨_,_,wt,_⟩ := gh_rud_closed_real_core Z real rud rt
  obtain ⟨q,yes⟩ := (gh_fixed_hit_exists Z wf.transitive rud real.1 wt).mp root
  refine ⟨T,D,q,⟨wf.function,wf.onto,lit,?_,wf.transitive,S,β,seed.transitive,lim,lev⟩,rud,wt,yes⟩
  intro a b u v au bv
  have ar := (wf.function.bound_l au).1
  have br := (wf.function.bound_l bv).1
  rw [← edges a b u v au bv,read,and_iff_right ar,and_iff_right br]
  rfl

/-- All names of both candidates agree on every incoming graph test
whose source names a probe. No common choice of representatives is used. -/
theorem gh_section_graph_probes (graph : GhSectionGraph Z w R f g E T D)
    (cv : ∀ a, M.mem a B ↔ M.mem a Q ∧ M.mem a v)
    (ct : ∀ a, M.mem a B ↔ M.mem a Q ∧ M.mem a t)
    (pv : Rd_entry_d p v D) (rt : Rd_entry_d r t D)
    (au : Rd_entry_d a u D) (uq : M.mem u Q) :
    GhSectionBit (M:=M) w f g E a p ↔ GhSectionBit (M:=M) w f g E a r := by
  rw [graph.edge a p u v au pv,graph.edge a r u t au rt]
  exact ((cv u).trans (and_iff_right uq)).symm.trans ((ct u).trans (and_iff_right uq))

#print axioms gh_section_graph
#print axioms gh_section_graph_probes
end UltimateL.Intro.RankMarker
