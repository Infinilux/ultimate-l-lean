import UltimateL_WoodinGHMartinScoreSection

/-! The complete native row table: genuine ballot rows for stems with
a good continuation, principal rows for every other stem. Replacement
uses uniqueness under agreement, rather than choosing continuations. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R C δ Q H T G η Y E O I : M.Domain}

def GhMSCompletedTowers (w R C δ Q H T G η Y E O I : M.Domain) : Prop :=
  ∀ x, M.mem x C → ∃ D N, Fn0_d w D N ∧
    (∀ n U, Rd_entry_d n U N ↔ M.mem n w ∧ GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U) ∧
    Td_coherent_tower_d η N ∧ GhJointThread (M:=M) w η N ∧
    ∀ n U, Rd_entry_d n U N → ∃ W, Rq_words_d n η W ∧ Maximal_d (ℳ:=M) W U ∧ FilterZF.Cc_d w W U

set_option maxHeartbeats 2600000 in
set_predicate GhMSFullRow / ghMSFullRow_m (w R C δ Q H T G η Y E O I B s U) in M using Z,J,Z.1 :=
  ⟪∃ n ∈ w, Fn0_d(n,w,s) ∧
    ((∃ x ∈ C, s ⊆ x ∧ GhMSBallotRow(w,R,C,δ,Q,H,T,G,η,Y,x,E,O,I,n,U)) ∨
     ((∀ x ∈ C, ¬ s ⊆ x) ∧ rd_entry0_sat_l(s,U,B)))⟫

include Z in
private theorem ms_ballot_row_unique {x n U V : M.Domain}
    (a : GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U)
    (b : GhMSBallotRow Z w R C δ Q H T G η Y x E O I n V) : U=V := by
  obtain ⟨W,ws,u⟩ := a
  obtain ⟨D,ds,v⟩ := b
  obtain rfl : W=D := Z.1.eq_of_same_members W D (fun r => (ws r).trans (ds r).symm)
  exact Z.1.eq_of_same_members U V (fun X => (u X).trans (v X).symm)

include Z in
set_option maxHeartbeats 3200000 in
theorem gh_ms_full_table {b : M.Domain} (real : Baire_d J w R) (idx : Fseq_space_d J w w I)
    (sub : M.MemberSubset C R) (bf : Fn0_d w η b)
    (towers : GhMSCompletedTowers Z w R C δ Q H T G η Y E O I) :
    ∃ A F, Fn0_d I A F ∧ GhRowLaw (M:=M) w η F ∧
      ∀ x, M.mem x C → ∀ n U, M.mem n w →
        (PrefixMeasureRow_d w x F n U ↔ GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U) := by
  have hw := real.1
  have typed {x} (xc : M.mem x C) := fn0_of_function_l K ((real.2 x).mp (sub x xc))
  obtain ⟨A,B,btab,_,bread⟩ := gh_principal_actual_table Z hw bf idx
  obtainₛ D,dr,F,ff,read := ⟪s ∈ I ↦ U | GhMSFullRow(w,R,C,δ,Q,H,T,G,η,Y,E,O,I,B,s,U)⟫ using J
  case total =>
    intro s si
    obtain ⟨n,nw,sf⟩ := (idx s).mp si
    have st := fn0_of_function_l K sf
    by_cases live : ∃ x, M.mem x C ∧ M.MemberSubset s x
    · obtain ⟨x,xc,sx⟩ := live
      obtain ⟨_,N,nf,nrd,_,_,_⟩ := towers x xc
      obtain ⟨U,_,nu⟩ := nf.2.1 n nw
      exact ⟨U,n,nw,st,.inl ⟨x,xc,sx,((nrd n U).mp nu).2⟩⟩
    · obtain ⟨U,_,su⟩ := btab.2.1 s si
      exact ⟨U,n,nw,st,.inr ⟨fun x xc sx => live ⟨x,xc,sx⟩,su⟩⟩
  case unique =>
    rintro s si U V ⟨n,nw,sf,u⟩ ⟨m,mw,tf,v⟩
    obtain rfl := sf.domain_eq_l Z.1 tf
    rcases u with ⟨x,xc,sx,u⟩|⟨none,su⟩ <;> rcases v with ⟨y,yc,sy,v⟩|⟨none',sv⟩
    · exact ms_ballot_row_unique Z u ((gh_ms_ballot_row_same_stem Z sf (typed xc) (typed yc) sx sy).mpr v)
    · exact (none' x xc sx).elim
    · exact (none y yc sy).elim
    · exact (fn0_function_l K btab).1.2 _ _ _ su sv
  have law s U (su : Rd_entry_d s U F) := ((read s U).mp su).2
  refine ⟨D,F,fn0_of_function_l K ff,?_,?_⟩
  · intro s n U nw sf su
    obtain ⟨m,mw,tf,alt⟩ := law s U su
    obtain rfl := sf.domain_eq_l Z.1 tf
    rcases alt with ⟨x,xc,_,r⟩|⟨_,up⟩
    · obtain ⟨_,N,_,nrd,_,_,rows⟩ := towers x xc
      exact rows n U ((nrd n U).mpr ⟨nw,r⟩)
    · obtain ⟨l,lw,W,r,uf,ws,rf,_,pr⟩ := ((bread s U).mp up).2
      obtain rfl := sf.domain_eq_l Z.1 uf
      obtain ⟨mx,complete⟩ := gh_principal_complete Z ((ws r).mpr rf) pr
      obtain ⟨k,sk⟩ := KP.exists_successor K w
      exact ⟨W,ws,mx,gh_row_cc ((sk w).mpr (.inr fun _ => Iff.rfl)) mx (complete k)⟩
  · intro x xc n U nw
    constructor
    · rintro ⟨s,sf,sx,su⟩
      obtain ⟨m,mw,tf,alt⟩ := law s U su
      obtain rfl := sf.domain_eq_l Z.1 tf
      rcases alt with ⟨y,yc,sy,row⟩|⟨none,_⟩
      · exact (gh_ms_ballot_row_same_stem Z sf (typed xc) (typed yc) sx sy).mpr row
      · exact (none x xc sx).elim
    · intro row
      obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K (typed xc)) nw
      have sx := (ds_restrict_iff_l J sf (fn0_function_l K (typed xc)).1).mp cut
      have st := fn0_of_function_l K sf
      exact ⟨s,st,sx,(read s U).mpr ⟨(idx s).mpr ⟨n,nw,sf⟩,n,nw,st,.inl ⟨x,xc,sx,row⟩⟩⟩

set_option maxHeartbeats 2800000 in
theorem gh_ms_raw_of_completed_towers {θ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (idx : Fseq_space_d J w w I) (sub : M.MemberSubset C R) (small : M.mem η θ)
    (norm : Fn0_d C W Y) (typed : ∀ c y, Rd_entry_d c y Y → Fn0_d w η y)
    (limit : ScaleLimitLaw w η C Y) (towers : GhMSCompletedTowers Z w R C δ Q H T G η Y E O I) :
    GhRawHom Z w θ C := by
  by_cases existsC : ∃ x, M.mem x C
  · obtain ⟨x,xc⟩ := existsC
    obtain ⟨b,_,xb⟩ := norm.2.1 x xc
    obtain ⟨A,F,tab,rows,reads⟩ := gh_ms_full_table Z real idx sub (typed x b xb) towers
    have cc := gh_choice_of_dc Z real.1 ⟨x,sub x xc⟩ dc
    obtain ⟨P,H',T',score⟩ := gh_ms_score_tree Z real cc sub norm typed limit
    refine ⟨η,P,I,H',T',A,F,small,idx,score.alphabet,score.words,score.tree,tab,rows,?_,score.projection⟩
    intro y yf hit N read
    have yc := (score.projection y yf).mp hit
    obtain ⟨_,L,_,lr,coh,joint,comp⟩ := towers y yc
    have same n U : Rd_entry_d n U N ↔ Rd_entry_d n U L := by
      exact (read n U).trans ((and_congr_right (reads y yc n U)).trans (lr n U).symm)
    refine ⟨fun n m U V nu mv nm => coh n m U V ((same n U).mp nu) ((same m V).mp mv) nm,
      ?_,fun D B bf accept => joint D B bf (fun n X nx => by
        obtain ⟨U,nu,xu⟩ := accept n X nx
        exact ⟨U,(same n U).mp nu,xu⟩)⟩
    intro n nw
    obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z real.1 (fn0_function_l K yf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K yf).1).mp cut
    have st := fn0_of_function_l K sf
    obtain ⟨U,_,su⟩ := tab.2.1 s ((idx s).mpr ⟨n,nw,sf⟩)
    have nu := (read n U).mpr ⟨nw,s,st,sx,su⟩
    have lu := (same n U).mp nu
    obtain ⟨W,ws,mx,_⟩ := comp n U lu
    refine gh_ms_ballot_section Z real.1 nw score st sx nu ((lr n U).mp lu).2 (fun D ds => ?_)
    exact (Z.1.eq_of_same_members W D (fun z => (ws z).trans (ds z).symm)) ▸ mx
  · exact gh_denormalize Z real ad dc th (gh_presented_empty Z real ad dc th (fun x xc => existsC ⟨x,xc⟩))


/-- The one remaining comparison-game step: an actual positive nested
cylinder projects its genuine ballot measure to the earlier one. -/
def GhMSPositiveProjection (w R C δ Q H T G η Y E O I : M.Domain) : Prop :=
  ∀ x, M.mem x C → ∀ n m U V, M.mem n w → (∃ i, M.mem i n) → M.mem m w → M.MemberSubset n m →
    GhMSBallotRow Z w R C δ Q H T G η Y x E O I n U →
    GhMSBallotRow Z w R C δ Q H T G η Y x E O I m V → Rq_project_at_d η n m U V

theorem gh_ms_completed_towers_of_projection {θ A e p J₀ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (clock : GhExactClock Z w E O) (input : GhMSBallotInputs Z w R θ A I e C δ Q H T G p η Y J₀)
    (proj : GhMSPositiveProjection Z w R C δ Q H T G η Y E O I) :
    GhMSCompletedTowers Z w R C δ Q H T G η Y E O I := by
  intro x xc
  have xr := ((input.good x).mp xc).1
  have xf := fn0_of_function_l K ((real.2 x).mp xr)
  have cc := gh_choice_of_dc Z real.1 ⟨x,xr⟩ dc
  refine gh_martin_live_tower_nonzero Z real input.histories clock ad cc (th.1.mem input.small_scores)
    input.dual_words xc input.dual input.gate (fun n nw nz => input.node n x nw nz xf ?_) (proj x xc)
  obtain ⟨u,ur,ux⟩ := gh_martin_tail_of_stem Z real nw xr (fun _ _ _ => Iff.rfl)
  exact ⟨u,ur,x,xr,xc,ux⟩

/-- Assemble all of Theorem 1.1 after the positive Claim 3 payoff is
supplied for these same native source charts. Nothing remains to prove
about the score tree, concentration, zero, or dead stems. -/
theorem gh_ms_presented_of_positive_projection {θ A e p J₀ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (clock : GhExactClock Z w E O) (input : GhMSBallotInputs Z w R θ A I e C δ Q H T G p η Y J₀)
    (sub : M.MemberSubset A R) (proj : GhMSPositiveProjection Z w R C δ Q H T G η Y E O I) :
    GhPresented Z w R θ A ∧ GhRawHom Z w θ A := by
  have towers := gh_ms_completed_towers_of_projection Z real ad dc th clock input proj
  obtain ⟨W,ws,graph⟩ := input.score_graph
  have norm c y (cy : Rd_entry_d c y Y) : Fn0_d w η y :=
    fn0_of_function_l K ((ws y).mp (graph.bound_l cy).2)
  exact gh_ms_constant_pullback Z input.histories input.numbering real ad dc th sub
    (gh_ms_raw_of_completed_towers Z real ad dc th input.histories (fun c hc => ((input.good c).mp hc).1)
      input.small_scores graph norm input.score_limit towers) input.good


#print axioms gh_ms_completed_towers_of_projection
#print axioms gh_ms_presented_of_positive_projection
#print axioms gh_ms_full_table
#print axioms gh_ms_raw_of_completed_towers
end UltimateL.Intro.RankMarker
