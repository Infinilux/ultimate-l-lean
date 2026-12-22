import UltimateL_WoodinGHLocalFlip

/-! The branch argument of Td_measured_projection_d.branch_l needs
only countably many choices. Use the internal DC selector to collect
the actual sections on the given tower. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Intro.WeakCollapse
variable {w R θ P Q H I T D L F N x y s t n m i U V X : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H) (idx : Fseq_space_d J w w I)

set_predicate GhSectionLaw / ghSectionLaw_m (w P Q T x N) in M :=
  ⟪∀ n ∈ w, ∃ E, Td_section_test_d(w,P,Q,T,x,N,n,E)⟫

include hw dc pair space in
theorem gh_section_branch (xf : Fn0_d w w x)
    (sec : GhSectionLaw (M := M) w P Q T x N) (joint : GhThreadLaw (M := M) w P N) :
    Tp_projection_d J w w Q H T x := by
  let ρ : Env M 6 := ⟨fun i => [N,x,T,Q,P,w].get i,fun _ => x⟩
  let φ : BinarySchema 6 := ⟨closedₛ td_section_test_m (.bound 7) (.bound 6) (.bound 5)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  have sat n E : φ.denote ρ n E ↔ Td_section_test_d w P Q T x N n E := by
    simp only [schema_eval,φ,td_section_test_sat_l Z.1]
    rfl
  obtain ⟨C,A,fn,read⟩ := gh_countable_collect Z hw dc φ ρ (fun n nw =>
    (sec n nw).imp fun _ h => (sat n _).mpr h)
  have hit n E (ne : Rd_entry_d n E A) := (sat n E).mp (read n E ne)
  obtain ⟨b,bf,thread⟩ := joint C A fn (fun n E ne => by
    obtain ⟨U,_,_,nu,eu,_⟩ := hit n E ne
    exact ⟨U,nu,eu⟩)
  obtain ⟨q,qf,zip⟩ := td_zip_exists_l Z pair xf bf
  refine (tp_zip_branch_l Z pair xf).mpr ⟨b,q,bf,qf,zip,?_⟩
  have fq := fn0_function_l K qf
  apply (tree_branch_l J Z hw space fq).mpr
  intro n nw
  obtain ⟨E,_,ne⟩ := fn.2.1 n nw
  obtain ⟨_,_,s,_,_,_,sf,sx,cut⟩ := hit n E ne
  obtain ⟨v,ve,vf,vb⟩ := thread n E ne
  obtain ⟨_,r,rt,rf,sr⟩ := (cut v).mp ve
  have sub := (Td_zip_d.subset_l Z sf vf rf sr zip).mpr ⟨sx,vb⟩
  exact ⟨r,rt,(ds_restrict_iff_l J (fn0_function_l K rf) fq.1).mpr sub⟩

set_predicate GhPoolEntry / ghPoolEntry_m (w P n U) in M :=
  ⟪∃ X, Rq_words_d(n,P,X) ∧ FilterZF.maximal_sat_d(X,U) ∧ FilterZF.Cc_d(w,X,U)⟫

set_predicate GhPoolTower / ghPoolTower_m (w P Q T D x N) in M :=
  ⟪Fn0_d(w,D,N) ∧ (∀ n U, rd_entry0_sat_l(n,U,N) → GhPoolEntry(w,P,n,U)) ∧
    GhCoherentLaw(P,N) ∧ GhSectionLaw(w,P,Q,T,x,N) ∧ GhThreadLaw(w,P,N)⟫

#print axioms gh_section_branch
end UltimateL.Intro.RankMarker
