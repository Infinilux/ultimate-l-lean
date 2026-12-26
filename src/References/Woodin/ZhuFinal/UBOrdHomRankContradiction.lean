import UBOrdHomLargeRun
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ x y N R U π K₀ C D ρ h : M.Domain}

set_predicate HomThreadRank / homThreadRank_m (w γ p L e x h r i) in M :=
  ⟪∃ n ∈ w, ∃ s, HomRunPrefix(γ,x,n,s) ∧
    ∃ k, rd_entry0_sat_l(s,k,L) ∧ ∃ b, Fn0_d(k,p,b) ∧ b ⊆ h ∧
      ∃ z, HomState(e,s,b,z) ∧ rd_entry0_sat_l(z,i,r)⟫

set_option maxHeartbeats 1400000 in
include Z in
theorem hom_thread_rank_contradiction
    (hw : M.IsOmega w) (finite : Fseq_space_d J w γ F) (words : Fseq_space_d J w p V)
    (clock : Fn0_d F w L)
    (cl : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k)
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    (xf : Fn0_d w γ x)
    (kf : Fn0_d w w K₀) (df : Fn0_d w C D)
    (kr : ∀ n k,Rd_entry_d n k K₀ ↔ M.mem n w ∧ HomRunClock (M:=M) γ x L n k)
    (dr : ∀ n C,Rd_entry_d n C D → HomRunReqSet Z w γ p q L O T e Q τ x n C)
    (hf : Fn0_d w p h)
    (thread : ∀ n k C,Rd_entry_d n k K₀ → Rd_entry_d n C D →
      ∃ b,M.mem b C ∧ Fn0_d k p b ∧ M.MemberSubset b h) : False := by
  -- Keep the existing public parameter for compatibility.
  have _ := kf
  have ctx n (nw : M.mem n w) :
      ∃ s k b a z i,Fn0_d n γ s ∧ M.MemberSubset s x ∧ M.mem s F ∧
        Rd_entry_d s k L ∧ Fn0_d k p b ∧ M.MemberSubset b h ∧ M.mem b V ∧ Rd_entry_d n a x ∧
        HomRequest Z w γ p q L O T e Q τ n s a b ∧ HomState (M:=M) e s b z ∧ Rd_entry_d z i r := by
    obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sr
    have sF := (finite s).mpr ⟨n,nw,sf⟩
    obtain ⟨k,kw,sk⟩ := clock.2.1 s sF
    have nk := (kr n k).mpr ⟨nw,s,⟨fn0_of_function_l K sf,sx⟩,sk⟩
    obtain ⟨C,_,nC⟩ := df.2.1 n nw
    obtain ⟨b,bc,bf,bh⟩ := thread n k C nk nC
    obtain ⟨a,_,na⟩ := xf.2.1 n nw
    have req := (run_req_read Z xf (dr n C nC) ⟨fn0_of_function_l K sf,sx⟩ na b).mp bc
    obtain ⟨_,z,zq,sz⟩ := req.1
    obtain ⟨i,_,zi⟩ := attr.rank.2.2 z zq
    exact ⟨s,k,b,a,z,i,fn0_of_function_l K sf,sx,sF,sk,bf,bh,
      (words b).mpr ⟨k,kw,fn0_function_l K bf⟩,na,req,sz,zi⟩
  obtain ⟨n,_,nw⟩ := hw.1.1
  obtain ⟨s,k,b,a,z,i,sf,sx,sF,sk,bf,bh,bV,na,req,sz,zi⟩ := ctx n nw
  obtainₛ Y,ys := ⟪i ∈ H | HomThreadRank(w,γ,p,L,e,x,h,r,i)⟫
  obtain ⟨j,jY,min⟩ := KP.mem_minimal_exists_d K ⟨i,(ys i).mpr
    ⟨attr.rank.output_mem_of_pairMember zi,n,nw,s,⟨sf,sx⟩,k,sk,b,bf,bh,z,sz,zi⟩⟩
  obtain ⟨_,n,nw,s,sx,k,sk,b,bf,bh,z,sz,zj⟩ := (ys j).mp jY
  obtain ⟨s',k',b',a,z',j',sf',sx',sF,sk',bf',bh',bV,na,req,sz',zj'⟩ := ctx n nw
  obtain rfl := run_prefix_unique Z xf sx ⟨sf',sx'⟩
  obtain rfl := (fn0_function_l K clock).1.2 s k k' sk sk'
  obtain rfl := run_prefix_unique (γ:=p) Z hf ⟨bf,bh⟩ ⟨bf',bh'⟩
  obtain rfl := hom_state_unique Z sz sz'
  obtain rfl := attr.rank.1.2 z j j' zj zj'
  obtain ⟨m,suc,mw⟩ := hw.1.2 n nw
  obtain ⟨t,l,c,a',z',i',tf,tx,tF,tl,cf,ch,cV,ma,req',tz,zi'⟩ := ctx m mw
  have ts := run_step Z hw (fn0_function_l K xf) mw suc (fn0_function_l K tf) tx
    (fn0_function_l K sf') ((ds_restrict_iff_l J (fn0_function_l K sf') (fn0_function_l K xf).1).mpr sx') na
  have kl := clock_monotone Z (cl s k sk) (cl t l tl) (clock.bound_l sk).2 (ts.subset_l J)
  have bc := ds_prefix_mono_l J (fn0_function_l K bf) (fn0_function_l K cf).1
    ((ds_restrict_iff_l J (fn0_function_l K bf) (fn0_function_l K hf).1).mpr bh)
    ((ds_restrict_iff_l J (fn0_function_l K cf) (fn0_function_l K hf).1).mpr ch) kl
  have drop := (hom_rank_step Z arena attr sig policy digit nw sf' sF tF (xf.bound_l na).2 ts
    bV cV bc req req'.1.1).2 z z' j i' sz tz zj zi'
  exact min i' ((ys i').mpr ⟨attr.rank.output_mem_of_pairMember zi',m,mw,t,⟨tf,tx⟩,l,tl,c,cf,ch,z',tz,zi'⟩) drop

#print axioms hom_thread_rank_contradiction
end UltimateL.HODSeat.UBScaleSource
