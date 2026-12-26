import UBOrdHomClosedBranch
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ R U π root P G : M.Domain}

set_option maxHeartbeats 1800000 in
include Z in
theorem hom_closed_win
    (hw : M.IsOmega w) (empty : ∀ b, ¬ M.mem b e) (ew : M.mem e w) (ev : M.mem e V)
    (real : Baire_d J w R) (runs : M.IsFunctionSpace J U w γ)
    (πfn : Fn0_d U R π) (cont : OrdContinuous (D:=M) w γ U R π)
    (finite : Fseq_space_d J w γ F) (words : Fseq_space_d J w p V)
    (clock : Fn0_d F w L)
    (cl : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (ofn : Fn0_d F I O) (ol : ∀ s v,Rd_entry_d s v O → OrdPrefixOut (M:=M) w R U π L s v)
    (pair : M.IsCartesianProduct J q w p) (space : Fseq_space_d J w q G)
    (tree : Tree_d G T)
    (proj : ∀ y,Fn0_d w w y → (Tp_projection_d J w w q G T y ↔ M.mem y P))
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (start : HomState (M:=M) e e e root) (rootq : ¬ M.mem root Q)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (τfn : Fn0_d S γ τ) :
    ∃ ρ,OrdWinner Z true w γ F ρ (PullPay π P) := by
  -- Keep the existing public parameter for compatibility.
  have _ := words
  obtain ⟨B₀,M₀,mf,br,law⟩ := closed_witness_table (o:=o) Z hw finite ev sig
  obtain ⟨ρ,st,read⟩ := closed_projected_strategy Z arena mf τfn
  refine ⟨ρ,st,fun x xf follow=>?_⟩
  have safe := closed_run_safe Z hw empty ew ev finite mf br law arena attr sig policy digit read start rootq xf follow
  obtain ⟨W,wf,wr⟩ := closed_run_table Z hw finite mf xf
  have next n m b c (nw : M.mem n w) (suc : M.SuccessorOf m n) (nb : Rd_entry_d n b W) (mc : Rd_entry_d m c W) := closed_run_next Z hw finite mf br law arena attr sig policy digit read xf follow safe wr nw suc nb mc
  obtain ⟨b,bf,all⟩ := closed_branch_witness Z hw real runs πfn cont finite clock cl wf wr xf mf arena attr safe
    (fun n m b c nw suc nb mc=>next n m b c nw suc nb mc)
  have xu := (runs x).mpr (fn0_function_l K xf)
  obtain ⟨y,yr,xy⟩ := πfn.2.1 x xu
  refine ⟨y,(proj y (fn0_of_function_l K ((real.2 y).mp yr))).mp ?_,xy⟩
  refine clock_nodes_imply_projection Z hw real runs finite πfn cont clock cl ol ofn pair space tree xf yr xy bf ?_
  intro n s k v nw sf sx sk sv
  have sF := (finite s).mpr ⟨n,nw,fn0_function_l K sf⟩
  obtain ⟨t,tV,st⟩ := mf.2.1 s sF
  have nt := (wr n t).mpr ⟨nw,s,⟨sf,sx⟩,st⟩
  obtain ⟨l,lw,sl,tf,u,su,z,zt,zf,zip⟩ :=
    closed_run_legal Z arena safe nw sF tV ⟨sf,sx⟩ st attr
  obtain rfl := (fn0_function_l K clock).1.2 s k l sk sl
  obtain rfl := (fn0_function_l K ofn).1.2 s v u sv su
  exact ⟨t,z,tf,all n t nt,zt,zf,zip⟩

#print axioms hom_closed_win
end UltimateL.HODSeat.UBScaleSource
