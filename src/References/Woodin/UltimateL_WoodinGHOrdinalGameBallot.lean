import UltimateL_WoodinGHFullBranchLift

/-! Voting with a different witness length at each input history. The
realized history is not chosen in advance: one internal table covers all
finite histories, and a separate full branch is extracted for each play. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhDecoratedMove / ghDecoratedMove_m (τ s r a) in M using Z.1 :=
  ⟪∃ z, kpair0_sat_l(z,s,r) ∧ rd_entry0_sat_l(z,a,τ)⟫

set_predicate GhRowVote / ghRowVote_m (τ s U a) in M using Z.1 :=
  ⟪∃ E ∈ U, ∀ r ∈ E, GhDecoratedMove(τ,s,r,a)⟫

include Z in
theorem gh_decorated_move_unique {α W τ s r a b : M.Domain}
    (tf : Fn0_d W α τ) (ha : GhDecoratedMove (M := M) τ s r a)
    (hb : GhDecoratedMove (M := M) τ s r b) : a = b := by
  obtain ⟨z,p,za⟩ := ha
  obtain ⟨z',p',zb⟩ := hb
  obtain rfl := kpair_unique_l M Z.1 p p'
  exact (fn0_function_l K tf).1.2 _ _ _ za zb

set_option maxHeartbeats 500000 in
include Z in
theorem gh_ordinal_row_vote {α κ U X W τ s : M.Domain}
    (ak : M.mem α κ) (ultra : Maximal_d (ℳ := M) X U)
    (complete : Ed_complete_d κ X U) (tf : Fn0_d W α τ)
    (total : ∀ r, M.mem r X → ∃ a, M.mem a α ∧ GhDecoratedMove (M := M) τ s r a) :
    ∃ a, M.mem a α ∧ GhRowVote (M := M) τ s U a ∧
      ∀ b, GhRowVote (M := M) τ s U b → a = b := by
  have ex : ∃ a, M.mem a α ∧ GhRowVote (M := M) τ s U a := by
    apply Classical.byContradiction
    intro miss
    obtainₛ P,pow := ⟪𝒫(X)⟫
    obtainₛ (point) f,ff,read := ⟪a ∈ α ↦ D ∈ U |
      ∀ r, r ∈ D ↔ r ∈ X ∧ ¬ GhDecoratedMove(τ,s,r,a)⟫ using J
    case value =>
      intro a aa
      obtainₛ E,e := ⟪r ∈ X | GhDecoratedMove(τ,s,r,a)⟫
      obtainₛ D,d := ⟪r ∈ X | ¬ r ∈ E⟫
      have du := (maximal_decides_d K pow ultra (show M.MemberSubset E X from
        fun r re => ((e r).mp re).1) d).resolve_left (fun eu =>
          miss ⟨a,aa,E,eu,fun r re => ((e r).mp re).2⟩)
      have law r := (d r).trans (and_congr_right fun rx =>
        not_congr ((e r).trans (and_iff_right rx)))
      exact ⟨D,du,law,fun D' d' => Z.1.eq_of_same_members _ _ fun r => (law r).trans (d' r).symm⟩
    obtain ⟨D,du,d⟩ := complete α ak f (fn0_of_function_l K ff)
    obtain ⟨r,rd⟩ := ultra.2.1 D du
    obtain ⟨rx,avoid⟩ := (d r).mp rd
    obtain ⟨a,aa,m⟩ := total r rx
    obtain ⟨V,vu,av⟩ := ff.2.2 a aa
    exact ((((read a V).mp av).2 r).mp (avoid a aa V vu av)).2 m
  obtain ⟨a,aa,ha⟩ := ex
  refine ⟨a,aa,ha,?_⟩
  rintro b ⟨D,du,d⟩
  obtain ⟨E,eu,e⟩ := ha
  obtain ⟨C,cu,ce,cd⟩ := ultra.1.2.2.2 E D eu du
  obtain ⟨r,rc⟩ := ultra.2.1 C cu
  exact gh_decorated_move_unique Z tf (e r (ce r rc)) (d r (cd r rc))


set_predicate GhAdaptiveBallot / ghAdaptiveBallot_m (C A τ s a) in M using Z.1 :=
  ⟪∃ t U, rd_entry0_sat_l(s,t,C) ∧ rd_entry0_sat_l(t,U,A) ∧ GhRowVote(τ,s,U,a)⟫

set_option maxHeartbeats 660000 in
theorem gh_ordinal_ballot_table {w α κ I H C A V p W τ : M.Domain}
    (ak : M.mem α κ) (index : Fseq_space_d J w w I)
    (schedule : Fn0_d H I C) (af : Fn0_d I V A)
    (rows : ∀ t k U, M.mem k w → Fn0_d k w t → Rd_entry_d t U A →
      ∃ X, Rq_words_d k p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ X U)
    (tf : Fn0_d W α τ)
    (total : ∀ s, M.mem s H → ∀ k, M.mem k w → ∀ r, Fn0_d k p r →
      ∃ a, M.mem a α ∧ GhDecoratedMove (M := M) τ s r a) :
    ∃ σ, Fn0_d H α σ ∧ ∀ s a, Rd_entry_d s a σ → GhAdaptiveBallot (M := M) C A τ s a := by
  obtainₛ (point) σ,sf,read := ⟪s ∈ H ↦ a ∈ α | GhAdaptiveBallot(C,A,τ,s,a)⟫ using J
  case value =>
    intro s sh
    obtain ⟨t,ti,st⟩ := schedule.2.1 s sh
    obtain ⟨k,kw,ft⟩ := (index t).mp ti
    obtain ⟨U,_,tu⟩ := af.2.1 t ti
    obtain ⟨X,xx,ultra,complete⟩ := rows t k U kw (fn0_of_function_l K ft) tu
    obtain ⟨a,aa,vote,uniq⟩ := gh_ordinal_row_vote Z ak ultra complete tf
      (fun r rx => total s sh k kw r ((xx r).mp rx))
    refine ⟨a,aa,⟨t,U,st,tu,vote⟩,?_⟩
    rintro b ⟨t',U',st',tu',vote'⟩
    obtain rfl := (fn0_function_l K schedule).1.2 _ _ _ st st'
    obtain rfl := (fn0_function_l K af).1.2 _ _ _ tu tu'
    exact uniq b vote'
  exact ⟨σ,fn0_of_function_l K sf,fun s a sa => ((read s a).mp sa).2⟩

/-- The response event on full witnesses at one input stage. -/
set_predicate GhBranchBallot / ghBranchBallot_m (w α p C τ σ x n b) in M using Z.1 :=
  ⟪∃ s t k a r, Fn0_d(n,α,s) ∧ s ⊆ x ∧ rd_entry0_sat_l(s,t,C) ∧
    Fn0_d(k,w,t) ∧ rd_entry0_sat_l(s,a,σ) ∧ Fn0_d(k,p,r) ∧ r ⊆ b ∧
    GhDecoratedMove(τ,s,r,a)⟫

set_option maxHeartbeats 1200000 in
theorem gh_ordinal_ballot_branch {w α κ I H C A p τ σ x y N Q G T : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w κ)
    (hist : Fseq_space_d J w α H) (index : Fseq_space_d J w w I)
    (schedule : Fn0_d H I C)
    (rows : ∀ t k U, M.mem k w → Fn0_d k w t → Rd_entry_d t U A →
      ∃ X, Rq_words_d k p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ X U)
    (sf : Fn0_d H α σ)
    (vote : ∀ s a, Rd_entry_d s a σ → GhAdaptiveBallot (M := M) C A τ s a)
    (xf : Fn0_d w α x)
    (along : ∀ s, M.MemberSubset s x → ∀ t, Rd_entry_d s t C → M.MemberSubset t y)
    (tower : ∀ k U, Rd_entry_d k U N ↔ M.mem k w ∧ PrefixMeasureRow_d w y A k U)
    (lift : GhFullBranchLift w p Q G T y N κ) :
    ∃ b q, Fn0_d w p b ∧ Fn0_d w Q q ∧ Branch_d G T q ∧ Td_zip_d y b q ∧
      ∀ n, M.mem n w → GhBranchBallot (M := M) w α p C τ σ x n b := by
  let Y := lift.Y
  let L := lift.V
  obtainₛ (point) F,ff,read := ⟪n ∈ w ↦ D ∈ L |
    ∀ b, b ∈ D ↔ b ∈ Y ∧ GhBranchBallot(w,α,p,C,τ,σ,x,n,b)⟫ using J
  case value =>
    intro n nw
    obtain ⟨s,fs,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have sx := (ds_restrict_iff_l J fs (fn0_function_l K xf).1).mp sc
    have sh := (hist s).mpr ⟨n,nw,fs⟩
    obtain ⟨a,_,sa⟩ := sf.2.1 s sh
    obtain ⟨t,U,st,tu,E,eu,e⟩ := vote s a sa
    obtain ⟨k,kw,ft⟩ := (index t).mp (schedule.bound_l st).2
    have tf := fn0_of_function_l K ft
    have ku := (tower k U).mpr ⟨kw,t,tf,along s sx t st,tu⟩
    obtain ⟨X,xx,u,_⟩ := rows t k U kw tf tu
    obtain ⟨X',Y',xx',yy',proj⟩ := lift.projection k U ku
    obtain rfl : X' = X := Z.1.eq_of_same_members _ _ fun r => (xx' r).trans (xx r).symm
    obtain rfl : Y' = lift.Y := Z.1.eq_of_same_members _ _ fun b => (yy' b).trans (lift.words b).symm
    have ex := u.1.1 E eu
    obtain ⟨D,d,dl⟩ := proj E ex
    obtainₛ B,law := ⟪b ∈ Y | GhBranchBallot(w,α,p,C,τ,σ,x,n,b)⟫
    have bl : M.mem B L := by
      refine lift.ultra.1.2.2.1 D B (dl.mp eu) ?_ (fun b bb => ((law b).mp bb).1)
      intro b bd
      obtain ⟨by',r,re,rb⟩ := (d b).mp bd
      exact (law b).mpr ⟨by',s,t,k,a,r,fn0_of_function_l K fs,sx,st,tf,sa,
        (xx r).mp (ex r re),rb,e r re⟩
    exact ⟨B,bl,law,fun B' law' => Z.1.eq_of_same_members _ _ fun b => (law b).trans (law' b).symm⟩
  obtain ⟨D,dl,d⟩ := lift.complete w wk F (fn0_of_function_l K ff)
  obtain ⟨E,el,e⟩ := lift.good
  obtain ⟨U,ul,ud,ue⟩ := lift.ultra.1.2.2.2 D E dl el
  obtain ⟨b,bu⟩ := lift.ultra.2.1 U ul
  obtain ⟨q,qf,br,zip⟩ := e b (ue b bu)
  obtain ⟨by',all⟩ := (d b).mp (ud b bu)
  refine ⟨b,q,(lift.words b).mp by',qf,br,zip,?_⟩
  intro n nw
  obtain ⟨B,bl,nb⟩ := ff.2.2 n nw
  exact ((((read n B).mp nb).2 b).mp (all n nw B bl nb)).2

#print axioms gh_ordinal_row_vote
#print axioms gh_ordinal_ballot_table
#print axioms gh_ordinal_ballot_branch
end UltimateL.Intro.RankMarker
