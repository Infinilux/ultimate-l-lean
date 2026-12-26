import UBOrdHomRankContradiction
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ R U π root P G : M.Domain}

set_option maxHeartbeats 1700000 in
include Z in
/-- The root in the open player's attractor gives a winning original
strategy. This is the high-completeness half of ordinal determinacy. -/
theorem hom_open_win
    (hw : M.IsOmega w) (empty : ∀ b, ¬ M.mem b e) (ew : M.mem e w)
    (real : Baire_d J w R) (runs : M.IsFunctionSpace J U w γ)
    (πfn : Fn0_d U R π) (finite : Fseq_space_d J w γ F) (words : Fseq_space_d J w p V)
    (index : Fseq_space_d J w w I) (clock : Fn0_d F w L)
    (cl : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (ofn : Fn0_d F I O) (ol : ∀ s v,Rd_entry_d s v O → OrdPrefixOut (M:=M) w R U π L s v)
    (tab : Fn0_d I Ctab Utab)
    (rows : ∀ v k μ,M.mem k w → Fn0_d k w v → Rd_entry_d v μ Utab →
      ∃ X,Rq_words_d k p X ∧ Maximal_d (ℳ:=M) X μ ∧ Ed_complete_d κ X μ)
    (hom : StrongPrefixHomogeneity Z w p q G T Utab)
    (proj : ∀ y,Fn0_d w w y → (Tp_projection_d J w w q G T y ↔ M.mem y P))
    (γk : M.mem γ κ) (wk : M.mem w κ) (dg : M.mem d γ)
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (start : HomState (M:=M) e e e root) (rootq : M.mem root Q)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (τfn : Fn0_d S γ τ) :
    ∃ ρ, OrdWinner Z false w γ F ρ (PullPay π P) := by
  have isUltra v μ (vu : Rd_entry_d v μ Utab) : ∃ X,Maximal_d (ℳ:=M) X μ := by
    obtain ⟨k,kw,vf⟩ := (index v).mp (tab.bound_l vu).1
    obtain ⟨X,_,ultra,_⟩ := rows v k μ kw (fn0_of_function_l K vf) vu
    exact ⟨X,ultra⟩
  obtain ⟨ρ,st,vote⟩ := hom_vote_strategy (L:=L) (T:=T) (Q:=Q) (e:=e) (p:=p) (q:=q) Z dg ofn tab τfn isUltra
  refine ⟨ρ,st,fun x xf follow yes=>?_⟩
  obtain ⟨y,yp,xy⟩ := yes
  have yr := (πfn.bound_l xy).2
  have yf := fn0_of_function_l K ((real.2 y).mp yr)
  obtain ⟨N,nf,nr⟩ := gh_normalized_prefix_tower Z hw index tab yf
  obtain ⟨coh,sec,complete⟩ := hom y yf ((proj y yf).mpr yp) N nr
  obtain ⟨K₀,C,D,kf,df,kr,dr⟩ := hom_run_tables (q:=q) (O:=O) (T:=T) (e:=e) (Q:=Q) (τ:=τ) Z hw finite words clock xf
  have large := hom_run_requests_large Z hw empty ew real runs finite words clock cl ofn ol tab rows isUltra γk
    arena attr start rootq sig policy digit τfn vote xf yr xy follow nf nr sec coh kf df kr dr
  have rowN m (mw : M.mem m w) : ∃ X μ,Rd_entry_d m μ N ∧ Rq_words_d m p X ∧
      Maximal_d (ℳ:=M) X μ ∧ Ed_complete_d κ X μ := by
    obtain ⟨μ,_,mu⟩ := nf.2.1 m mw
    obtain ⟨_,v,vf,_,vu⟩ := (nr m μ).mp mu
    obtain ⟨X,wx,ultra,comp⟩ := rows v m μ mw vf vu
    exact ⟨X,μ,mu,wx,ultra,comp⟩
  obtain ⟨b,bf,thread⟩ := ordinal_clock_thread Z hw wk kf df rowN
    (fun m U V mu mv=>(fn0_function_l K nf).1.2 m U V mu mv)
    large complete
  exact hom_thread_rank_contradiction Z hw finite words clock cl arena attr sig policy digit xf kf df kr dr bf thread

#print axioms hom_open_win
end UltimateL.HODSeat.UBScaleSource
