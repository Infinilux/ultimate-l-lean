import UltimateL_WoodinGHMartinLiveTower

/-! Stage zero is the principal row on the empty word. No association of
the first move to a history, order comparison of bad witnesses, or
nonempty-stage routing is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e B δ Q H T G P Y σ E O U W X V n m z : M.Domain}

private theorem empty_word (zero : ∀ a, ¬ M.mem a z) (P : M.Domain) :
    Fn0_d (M:=M) z P z :=
  ⟨fun p h => (zero p h).elim,fun i h => (zero i h).elim,fun i h => (zero i h).elim⟩

include Z in
private theorem eq_empty_word {p : M.Domain} (zero : ∀ a, ¬ M.mem a z) (f : Fn0_d z P p) : p=z :=
  Z.1.eq_of_same_members p z fun a => iff_of_false
    (fun h => by obtain ⟨i,hi,_⟩ := f.1 a h; exact zero i hi) (zero a)

private theorem empty_paste_self (hw : M.IsOmega w) (zw : M.mem z w) (zero : ∀ a, ¬ M.mem a z)
    (σ : M.Domain) : GhMSPaste Z w z σ σ σ := by
  have flip {i j} (jw : M.mem j w) (add : M.IsOrdinalAddition J i z j) : i=j :=
    Structure.natural_add_comm Z J hw zw jw add ((ZF.ordinalAddition_zero_iff Z J zero).mpr rfl)
  intro i iw d
  constructor
  · intro id'
    obtain ⟨v,add,_⟩ := ZF.ordinalAddition_existsUnique Z J z ((hw.isOrdinal K).mem iw)
    exact .inr ⟨i,iw,flip iw add ▸ add,id'⟩
  · rintro (⟨zi,_⟩|⟨j,jw,add,jd⟩)
    · exact (zero i zi).elim
    · exact (flip jw add).symm ▸ jd

/-- At a good code, Player II can always use the same good continuation
at stage zero. The only score prefix it offers is the empty graph. -/
theorem gh_martin_zero_ballot (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (ad : AD_d J)
    (zw : M.mem z w) (zero : ∀ a, ¬ M.mem a z) (sf : Fn0_d w w σ) (good : M.mem σ B)
    (norm : ∃ V, Fn0_d B V Y) (words : Rq_words_d z P W) (sub : M.MemberSubset X W) :
    GhMartinBallot Z w R B δ Q H T G P Y z σ E O I X ↔ M.mem z X := by
  have sr := (real.2 σ).mpr (fn0_function_l K sf)
  have self := empty_paste_self Z real.1 zw zero σ
  constructor
  · intro ballot
    apply Classical.byContradiction
    intro no
    exact gh_martin_ballot_proper Z real fs clock.turns zw sf ⟨σ,sr,σ,sr,good,self⟩
      (fun a ax => no (eq_empty_word Z zero ((words a).mp (sub a ax)) ▸ ax)) ballot
  · intro zx
    apply Classical.byContradiction
    intro no
    obtain ⟨f,one,lose⟩ := gh_martin_attack Z real fs clock ad no
    obtain ⟨u,ur,su⟩ := one.1.2.2 σ sr
    obtain ⟨x,px⟩ := gh_martin_play_at Z real zw sf ur
    apply lose σ u su x σ px ⟨sr,self⟩
    by_cases xb : M.mem x B
    · obtain ⟨_,nf⟩ := norm
      obtain ⟨g,_,gx⟩ := nf.2.1 x xb
      obtain ⟨h,_,hs⟩ := nf.2.1 σ good
      exact .inr (.inr ⟨xb,good,g,h,gx,hs,fun i hi => (zero i hi).elim,z,zx,empty_word zero P,
        fun a ha => (zero a ha).elim⟩)
    · exact .inl ⟨xb,good⟩


/-- Literal membership in the actual zero ballot row, not an auxiliary
principal measure introduced in its place. -/
theorem gh_martin_zero_row (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (ad : AD_d J)
    (zw : M.mem z w) (zero : ∀ a, ¬ M.mem a z) (sf : Fn0_d w w σ) (good : M.mem σ B)
    (norm : ∃ V, Fn0_d B V Y) (row : GhMSBallotRow Z w R B δ Q H T G P Y σ E O I z U) :
    ∃ W, Rq_words_d z P W ∧ Maximal_d (ℳ:=M) W U ∧
      ∀ A, M.mem A U ↔ M.MemberSubset A W ∧ M.mem z A := by
  obtain ⟨W,ws,b⟩ := row
  have zr := (ws z).mpr (empty_word zero P)
  have rd A : M.mem A U ↔ M.MemberSubset A W ∧ M.mem z A := by
    refine (b A).trans ⟨fun ⟨sub,h⟩ => ⟨sub,?_⟩,fun ⟨sub,h⟩ => ⟨sub,?_⟩⟩
    · exact (gh_martin_zero_ballot Z real fs clock ad zw zero sf good norm ws sub).mp h
    · exact (gh_martin_zero_ballot Z real fs clock ad zw zero sf good norm ws sub).mpr h
  refine ⟨W,ws,?_,rd⟩
  apply maximal_of_decides_d K
  · refine ⟨fun A h => ((rd A).mp h).1,(rd W).mpr ⟨fun _ => id,zr⟩,?_,?_⟩
    · intro A D h incl sub
      exact (rd D).mpr ⟨sub,incl _ ((rd A).mp h).2⟩
    · intro A D h k
      exact ⟨W,(rd W).mpr ⟨fun _ => id,zr⟩,fun r rw => eq_empty_word Z zero ((ws r).mp rw) ▸ ((rd A).mp h).2,
        fun r rw => eq_empty_word Z zero ((ws r).mp rw) ▸ ((rd D).mp k).2⟩
  · intro A h
    exact ⟨z,((rd A).mp h).2⟩
  · intro A D sub diff
    by_cases za : M.mem z A
    · exact .inl ((rd A).mpr ⟨sub,za⟩)
    · exact .inr ((rd D).mpr ⟨fun r h => ((diff r).mp h).1,(diff z).mpr ⟨zr,za⟩⟩)

include Z in
/-- Projecting any proper later row to the genuine zero row is automatic:
the lift of a zero-stage subtest is all later words or none. -/
theorem gh_martin_zero_projection {A : M.Domain} (zero : ∀ a, ¬ M.mem a z)
    (zs : Rq_words_d z P W) (ms : Rq_words_d m P A)
    (rd : ∀ D, M.mem D U ↔ M.MemberSubset D W ∧ M.mem z D)
    (full : M.mem A V) (proper : FilterZF.Proper_d (ℳ:=M) V) : Rq_project_at_d P z m U V := by
  refine ⟨W,A,zs,ms,?_⟩
  intro D sub
  by_cases zin : M.mem z D
  · exact ⟨A,fun r => ⟨fun h => ⟨h,z,zin,fun a az => (zero a az).elim⟩,And.left⟩,
      iff_of_true ((rd D).mpr ⟨sub,zin⟩) full⟩
  · refine ⟨z,fun r => iff_of_false (zero r) (fun ⟨_,u,ud,_⟩ => zin ?_),iff_of_false
      (fun du => zin ((rd D).mp du).2) (fun zv => (proper z zv).elim (fun a => zero a))⟩
    exact eq_empty_word Z zero ((zs u).mp (sub u ud)) ▸ ud


set_option maxHeartbeats 3500000 in
/-- Assemble the actual tower at a good code using only positive-stage
nodes and only comparisons with positive earlier stage. There is no
zero-stage merge, bare initial alphabet, or supplied principal measure. -/
theorem gh_martin_live_tower_nonzero {p : M.Domain}
    (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (clock : GhExactClock Z w E O) (ad : AD_d J) (cc : Rcc_d J w R)
    (op : M.IsOrdinal P) (space : Fseq_space_d J w Q H) (inB : M.mem σ B)
    (dual : ∀ x, M.mem x R → (Tp_projection_d J w w Q H T x ↔ ¬ M.mem x B))
    (gate : GhMSDomainGate (M:=M) w δ I e p G)
    (nodes : ∀ n, M.mem n w → (∃ i, M.mem i n) → GhMSNode Z w R B δ Q H T G P Y n σ)
    (proj : ∀ n m U V, M.mem n w → (∃ i, M.mem i n) → M.mem m w → M.MemberSubset n m →
      GhMSBallotRow Z w R B δ Q H T G P Y σ E O I n U →
      GhMSBallotRow Z w R B δ Q H T G P Y σ E O I m V → Rq_project_at_d P n m U V) :
    ∃ C N, Fn0_d w C N ∧
      (∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ GhMSBallotRow Z w R B δ Q H T G P Y σ E O I n U) ∧
      Td_coherent_tower_d P N ∧ GhJointThread (M:=M) w P N ∧
      ∀ n U, Rd_entry_d n U N → ∃ W, Rq_words_d n P W ∧ Maximal_d (ℳ:=M) W U ∧ FilterZF.Cc_d w W U := by
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨s,sz,sw⟩ := real.1.1.2 z zw
  have node := nodes s sw ⟨z,(sz z).mpr (.inr (fun _ => Iff.rfl))⟩
  have zeroRow {n U} (nw : M.mem n w) (empty : ∀ i, ¬ M.mem i n)
      (row : GhMSBallotRow Z w R B δ Q H T G P Y σ E O I n U) :=
    gh_martin_zero_row Z real fs clock ad nw empty node.code inB node.scoring.graph row
  obtain ⟨C,N,nf,read⟩ := gh_martin_ballot_table Z w R B δ Q H T G P Y σ E O I
  have maximal n U (nu : Rd_entry_d n U N) : ∃ W, Rq_words_d n P W ∧ Maximal_d (ℳ:=M) W U := by
    obtain ⟨nw,row⟩ := (read _ _).mp nu
    by_cases pos : ∃ i, M.mem i n
    · obtain ⟨W,ws,rd⟩ := row
      exact ⟨W,ws,gh_martin_ballot_maximal Z real fs clock ad (nodes n nw pos) ws rd⟩
    · obtain ⟨W,ws,max,_⟩ := zeroRow nw (fun i h => pos ⟨i,h⟩) row
      exact ⟨W,ws,max⟩
  have coh : Td_coherent_tower_d P N := by
    intro n m U V nu mv nm
    obtain ⟨nw,ur⟩ := (read _ _).mp nu
    by_cases pos : ∃ i, M.mem i n
    · exact proj n m U V nw pos (nf.bound_l mv).1 nm ur ((read _ _).mp mv).2
    · have empty i (h : M.mem i n) := pos ⟨i,h⟩
      obtain ⟨W,ws,_,rd⟩ := zeroRow nw empty ur
      obtain ⟨A,as',am⟩ := maximal m V mv
      exact gh_martin_zero_projection Z empty ws as' rd am.1.2.1 am.2.1
  have rows n U (nu : Rd_entry_d n U N) : ∃ W, Rq_words_d n P W ∧ IsFilter_d (ℳ:=M) W U := by
    obtain ⟨W,ws,ultra⟩ := maximal n U nu
    exact ⟨W,ws,ultra.1⟩
  obtain ⟨_,norm⟩ := node.scoring.graph
  have joint := gh_martin_ballot_tower_complete Z real fs clock cc node.scoring.ord op
    node.scoring.pair space node.code inB dual gate.exhaust gate.down norm node.scoring.typed rows coh (by
      intro n U X nu xu
      obtain ⟨_,_,_,row⟩ := (read _ _).mp nu
      exact ((row X).mp xu).2)
  refine ⟨C,N,nf,read,coh,joint,?_⟩
  intro n U nu
  obtain ⟨W,ws,ultra⟩ := maximal n U nu
  exact ⟨W,ws,ultra,gh_martin_row_complete Z real.1 nf rows coh joint nu ws⟩

#print axioms gh_martin_live_tower_nonzero

#print axioms gh_martin_zero_projection
#print axioms gh_martin_zero_row

#print axioms gh_martin_zero_ballot
end UltimateL.Intro.RankMarker
