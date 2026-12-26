import UBOrdHomReply
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ : M.Domain}

set_predicate HomGood / homGood_m (w p q L O T e Q s b) in M :=
  ⟪HomLegal(w,p,q,L,O,T,s,b) ∧ ∃ x ∈ Q, HomState(e,s,b,x)⟫

set_predicate HomGoodSet / homGoodSet_m (w p q L O T e Q s C) in M :=
  ⟪∀ b, b ∈ C ↔ HomGood(w,p,q,L,O,T,e,Q,s,b)⟫

set_predicate HomVote / homVote_m (w γ p q L O T e Q τ Utab s a) in M :=
  ⟪a ∈ γ ∧ ∃ v U, rd_entry0_sat_l(s,v,O) ∧ rd_entry0_sat_l(v,U,Utab) ∧
    ∃ C ∈ U, ∀ b, b ∈ C ↔ HomGood(w,p,q,L,O,T,e,Q,s,b) ∧ HomReplyValue(e,s,τ,b,a)⟫

set_predicate HomVoteChoice / homVoteChoice_m (w γ p q L O T e Q τ Utab d s a) in M :=
  ⟪HomVote(w,γ,p,q,L,O,T,e,Q,τ,Utab,s,a) ∨
    (GhEqual(a,d) ∧ ¬ ∃ c ∈ γ, HomVote(w,γ,p,q,L,O,T,e,Q,τ,Utab,s,c))⟫

include Z in
theorem hom_good_set {X s k : M.Domain}
    (clock : Fn0_d F w L) (sk : Rd_entry_d s k L) (words : Rq_words_d k p X) :
    ∃ C,HomGoodSet (M:=M) w p q L O T e Q s C := by
  obtainₛ C,cs := ⟪b ∈ X | HomGood(w,p,q,L,O,T,e,Q,s,b)⟫
  refine ⟨C,fun b=>(cs b).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨⟨l,lw,sl,bf,_⟩,_⟩
  have eq := (fn0_function_l K clock).1.2 s l k sl sk
  exact (words b).mpr (eq ▸ bf)

include Z in
theorem hom_vote_from_large {s v U X C : M.Domain}
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (sf : M.mem s F) (row : Rd_entry_d s v O) (vu : Rd_entry_d v U Utab)
    (fn : Fn0_d S γ τ) (sub : M.MemberSubset X V)
    (ultra : Maximal_d (ℳ:=M) X U) (complete : Ed_complete_d κ X U)
    (γk : M.mem γ κ) (cu : M.mem C U) (good : HomGoodSet (M:=M) w p q L O T e Q s C) :
    ∃ a,M.mem a γ ∧ HomVote (M:=M) w γ p q L O T e Q τ Utab s a := by
  obtain ⟨f,ff,read⟩ := hom_reply_value Z arena fn sf sub
  obtain ⟨a,D,ag,du,law,_⟩ := ordinal_measure_vote Z ultra complete γk cu ff
  refine ⟨a,ag,ag,v,U,row,vu,D,du,fun b=>(law b).trans ?_⟩
  exact ⟨fun ⟨bc,ba⟩=>⟨(good b).mp bc,((read b a).mp ba).2⟩,
    fun ⟨bg,ba⟩=>⟨(good b).mpr bg,(read b a).mpr ⟨ultra.1.1 C cu b ((good b).mpr bg),ba⟩⟩⟩

include Z in
theorem hom_vote_unique {s a b : M.Domain}
    (out : Fn0_d F I O) (tab : Fn0_d I Ctab Utab) (fn : Fn0_d S γ τ)
    (isUltra : ∀ v U,Rd_entry_d v U Utab → ∃ X,Maximal_d (ℳ:=M) X U)
    (ha : HomVote (M:=M) w γ p q L O T e Q τ Utab s a)
    (hb : HomVote (M:=M) w γ p q L O T e Q τ Utab s b) : a=b := by
  obtain ⟨_,v,U,sv,vu,C,cu,cr⟩ := ha
  obtain ⟨_,v',U',sv',vu',D,du,dr⟩ := hb
  obtain rfl := (fn0_function_l K out).1.2 s v v' sv sv'
  obtain rfl := (fn0_function_l K tab).1.2 v U U' vu vu'
  obtain ⟨X,ultra⟩ := isUltra v U vu
  obtain ⟨G,gu,gc,gd⟩ := ultra.1.2.2.2 C D cu du
  obtain ⟨t,tg⟩ := ultra.2.1 G gu
  obtain ⟨x,sx,xa⟩ := ((cr t).mp (gc t tg)).2
  obtain ⟨y,sy,yb⟩ := ((dr t).mp (gd t tg)).2
  obtain rfl := hom_state_unique Z sx sy
  exact (fn0_function_l K fn).1.2 x a b xa yb

include Z in
theorem hom_vote_strategy (dg : M.mem d γ)
    (ofn : Fn0_d F I O) (tab : Fn0_d I Ctab Utab) (fn : Fn0_d S γ τ)
    (isUltra : ∀ v U,Rd_entry_d v U Utab → ∃ X,Maximal_d (ℳ:=M) X U) :
    ∃ ρ,Gm_strategy_d J false w γ F ρ ∧
      ∀ s a,Rd_entry_d s a ρ → HomVoteChoice (M:=M) w γ p q L O T e Q τ Utab d s a := by
  classical
  obtain ⟨J₀,own⟩ := gm_turns_l Z false w γ F
  obtainₛ (point) ρ,rf,read := ⟪s ∈ J₀ ↦ a ∈ γ | a ∈ γ ∧ HomVoteChoice(w,γ,p,q,L,O,T,e,Q,τ,Utab,d,s,a)⟫ using J
  case total =>
    intro s so
    by_cases hit : ∃ a,M.mem a γ ∧ HomVote (M:=M) w γ p q L O T e Q τ Utab s a
    · obtain ⟨a,ag,h⟩ := hit
      exact ⟨a,ag,.inl h⟩
    · exact ⟨d,dg,.inr ⟨rfl,hit⟩⟩
  case unique =>
    intro s _ a b ⟨ag,ha⟩ ⟨bg,hb⟩
    rcases ha with ha|ha <;> rcases hb with hb|hb
    · exact hom_vote_unique Z ofn tab fn isUltra ha hb
    · exact (hb.2 ⟨a,ag,ha⟩).elim
    · exact (ha.2 ⟨b,bg,hb⟩).elim
    · exact ha.1.trans hb.1.symm
  exact ⟨ρ,⟨J₀,own,fn0_of_function_l K rf⟩,fun s a sa=>((read s a).mp sa).2.2⟩

#print axioms hom_good_set
#print axioms hom_vote_from_large
#print axioms hom_vote_strategy
end UltimateL.HODSeat.UBScaleSource
