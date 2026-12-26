import UltimateL_WoodinGHDiagonalExtendReply
import UltimateL_WoodinGHClosedGameCanonical

/-! Set-coded deadline edges for the local game and their actual
comparison in the already-constructed safety rank. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhSliceOldRange / ghSliceOldRange_m (h Old) in M :=
  ⟪∀ b, b ∈ Old ↔ ∃ x, rd_entry0_sat_l(x,b,h)⟫

/-- Arena endpoint legality is checked separately. This is the further
local move test: take the next round, extend the old graph, cover the
challenge, and meet all scheduled operations on the literal old range. -/
set_predicate GhSliceDeadlineEdge / ghSliceDeadlineEdge_m (w Ar Ops s c t) in M :=
  ⟪∃ l ∈ w, ∃ n ∈ w, ∃ h h', kpair0_sat_l(s,l,h) ∧ kpair0_sat_l(t,n,h') ∧
    KP.succ0_sat_l(n,l) ∧ h ⊆ h' ∧ (∃ a, rd_entry0_sat_l(c,a,h')) ∧
    ∃ Old, GhSliceOldRange(h,Old) ∧ ∀ p b, GhSliceDeadlineJob(w,n,Old,Ar,p) →
      GhSliceDeadlineValue(Ops,p,b) → ∃ x, rd_entry0_sat_l(x,b,h')⟫

theorem gh_slice_graph_old_range {D H κ m F A d h Old : M.Domain}
    (dd : M.mem d D) (ff : Fn0_d m H F)
    (ranks : ∀ f, M.mem f H → Fn0_d D κ f)
    (graph : ∀ x b, Rd_entry_d x b h ↔ GhSlicePair (M:=M) m F A d x b)
    (range : ∀ b, M.mem b Old ↔ ∃ i, M.mem i m ∧ Rd_entry_d i b A) :
    GhSliceOldRange (M:=M) h Old := by
  intro b
  constructor
  · intro bo
    obtain ⟨i,im,ib⟩ := (range b).mp bo
    obtain ⟨f,fh,if'⟩ := ff.2.1 i im
    obtain ⟨x,_,dx⟩ := (ranks f fh).2.1 d dd
    exact ⟨x,(graph x b).mpr ⟨i,im,⟨f,if',dx⟩,ib⟩⟩
  · rintro ⟨x,xb⟩
    obtain ⟨i,im,_,ib⟩ := (graph x b).mp xb
    exact (range b).mpr ⟨i,im,ib⟩

include Z in
theorem gh_slice_deadline_edge_of_reply {w m₀ F₀ A₀ d l n Ar Ops c a x s t h₀ h Old : M.Domain}
    (lw : M.mem l w) (nw : M.mem n w) (next : M.SuccessorOf n l)
    (sCode : KPair_d M s l h₀) (tCode : KPair_d M t n h)
    (oldRel : M.IsSetRelation J h₀)
    (oldGraph : ∀ v b, Rd_entry_d v b h₀ ↔ GhSlicePair (M:=M) m₀ F₀ A₀ d v b)
    (extends' : ∀ v b, GhSlicePair (M:=M) m₀ F₀ A₀ d v b → Rd_entry_d v b h)
    (oldRange : GhSliceOldRange (M:=M) h₀ Old)
    (cf : M.IsSetFunction J c) (dx : Rd_entry_d d x c)
    (cover : ∃ v, Rd_entry_d d v c ∧ Rd_entry_d v a h)
    (deadline : ∀ p b, GhSliceDeadlineJob (M:=M) w n Old Ar p →
      GhSliceDeadlineValue (M:=M) Ops p b → ∃ v, Rd_entry_d v b h) :
    GhSliceDeadlineEdge (M:=M) w Ar Ops s x t := by
  refine ⟨l,lw,n,nw,h₀,h,sCode,tCode,next,?_,?_,Old,oldRange,deadline⟩
  · intro p pp
    obtain ⟨v,b,pvb⟩ := oldRel p pp
    obtain ⟨r,rvb,rh⟩ := extends' v b ((oldGraph v b).mp ⟨p,pvb,pp⟩)
    exact J.unique rvb pvb ▸ rh
  · obtain ⟨v,dv,va⟩ := cover
    exact ⟨a,(cf.2 d v x dv dx) ▸ va⟩

/-- A local edge together with the actual native least-challenge solver
whose rank graph is the corresponding row of L. No ordinal decrease is
included in this data. -/
structure GhSliceArenaAnswer (S L s t d : M.Domain) where
  states : M.Domain
  alphabet : M.Domain
  edges : M.Domain
  game : GhSafetySolution (M:=M) states alphabet edges
  source : M.Domain
  target : M.Domain
  letter : M.Domain
  readSource : ∃ p, KPair_d M p s d ∧ Rd_entry_d p source S
  readTarget : ∃ p, KPair_d M p t d ∧ Rd_entry_d p target S
  readRank : Rd_entry_d d game.D L
  move : Rd_entry_d source letter game.τ
  endpoint : M.mem target states
  edge : GhSafetyEdge (M:=M) edges source letter target

include Z in
theorem gh_slice_arena_answer_drop {S L s t d i : M.Domain}
    (sf : M.IsSetFunction J S) (lf : M.IsSetFunction J L)
    (A : GhSliceArenaAnswer (M:=M) S L s t d)
    (old : GhDiagonalPointRank (M:=M) S L s d i) :
    ∃ j, GhDiagonalPointRank (M:=M) S L t d j ∧ M.mem j i := by
  obtain ⟨p,z,R,ps,pz,dR,zi⟩ := old
  obtain ⟨q,qs,qz⟩ := A.readSource
  have ep := J.unique ps qs
  subst q
  have ez := sf.2 p z A.source pz qz
  have er := lf.2 d R A.game.D dR A.readRank
  have hit : Rd_entry_d A.source i A.game.D := ez ▸ er ▸ zi
  obtain ⟨j,ji,hj⟩ := A.game.down A.source A.letter A.move i hit A.target A.endpoint A.edge
  obtain ⟨r,rt,rv⟩ := A.readTarget
  exact ⟨j,⟨r,A.target,A.game.D,rt,rv,A.readRank,hj⟩,ji⟩

include Z in
/-- The remaining large-reply input says only that a new diagonal
candidate has legal local arena edges for the *actual challenges*.
The strictly smaller mod-U rank is now a theorem, not an assumption. -/
theorem gh_diagonal_no_bad_of_arena_answers {w D U C κ S L z : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (cc : FilterZF.Cc_d w D U)
    (base : FilterZF.Base_d (ℳ:=M) D U) (zk : M.mem z κ)
    (sf : M.IsSetFunction J S) (lf : M.IsSetFunction J L)
    (rfun : ∀ d R, Rd_entry_d d R L → M.IsSetFunction J R)
    (bound : ∀ d R, Rd_entry_d d R L → ∀ h i, Rd_entry_d h i R → M.mem i κ)
    (reply : ∀ s, M.mem s C → GhDiagonalBad (M:=M) D U S L s →
      ∃ t, M.mem t C ∧ ∃ B, M.mem B U ∧
        ∀ d, M.mem d B → Nonempty (GhSliceArenaAnswer (M:=M) S L s t d)) :
    ∀ o, M.mem o C → ¬ GhDiagonalBad (M:=M) D U S L o := by
  apply gh_diagonal_no_bad_from_local_charts Z hw dc cc zk sf lf rfun bound
  intro s sc bad
  obtain ⟨t,tc,B,bu,has⟩ := reply s sc bad
  obtain ⟨E,eu,old⟩ := bad
  obtain ⟨F,fu,fb,fe⟩ := base.meet B E bu eu
  refine ⟨t,tc,F,fu,fun d df => ?_⟩
  obtain ⟨dd,i,di⟩ := old d (fe d df)
  obtain ⟨A⟩ := has d (fb d df)
  obtain ⟨j,dh,ji⟩ := gh_slice_arena_answer_drop Z sf lf A di
  exact ⟨dd,j,i,dh,di,ji⟩

#print axioms gh_slice_graph_old_range
#print axioms gh_slice_deadline_edge_of_reply
#print axioms gh_slice_arena_answer_drop
#print axioms gh_diagonal_no_bad_of_arena_answers
end UltimateL.Intro.RankMarker
