import UBOrdHomVote
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ p q F V L O T e o S E B A Q H r σ d τ I Utab Ctab κ : M.Domain}

set_predicate HomRequest / homRequest_m (w γ p q L O T e Q τ n s a b) in M using Z, J, Z.1 :=
  ⟪HomGood(w,p,q,L,O,T,e,Q,s,b) ∧
    (¬ gm_even_sat_l(w,n) → HomReplyValue(e,s,τ,b,a))⟫

include Z in
/-- If the old witness is good and on the current II move gives the
selected digit, every actual legal extension of that witness is good,
and its actual attractor rank strictly drops. -/
theorem hom_rank_step
    (arena : HomArena Z w γ p q F V L O T e o S E B A)
    (attr : RankedAttractor Z S E B A Q H r)
    (sig : Fn0_d S S σ) (policy : ∀ x y,Rd_entry_d x y σ → HomPolicyMove (M:=M) E B A Q r x y)
    (digit : ∀ x c,Rd_entry_d x c τ → HomDigitChoice Z w γ F V e o σ d x c)
    {n s t a b c : M.Domain} (nw : M.mem n w) (sn : Fn0_d n γ s)
    (sf : M.mem s F) (tf : M.mem t F) (ag : M.mem a γ) (ts : Fseq_end_d J w t s a)
    (bv : M.mem b V) (cv : M.mem c V) (bc : M.MemberSubset b c)
    (good : HomRequest Z w γ p q L O T e Q τ n s a b)
    (legal : HomLegal (M:=M) w p q L O T t c) :
    HomGood (M:=M) w p q L O T e Q t c ∧
      ∀ x y i j,HomState (M:=M) e s b x → HomState (M:=M) e t c y →
        Rd_entry_d x i r → Rd_entry_d y j r → M.mem j i := by
  obtain ⟨⟨oldLegal,x,xq,sx⟩,reply⟩ := good
  obtain ⟨xs,xb,xa⟩ := hom_complete_facts Z arena sf bv sx sn nw
  obtain ⟨z,tz⟩ := hom_state_exists Z o t b
  obtain ⟨zs,nzb,nza⟩ := hom_pending_facts Z arena tf bv tz
  have xz := (hom_complete_edges Z arena sf bv sx).mpr ⟨t,tf,a,ag,ts,tz⟩
  have nb : ¬ M.mem x B := fun h=>(xb.mp h) oldLegal
  have ⟨zq,drop₁⟩ : M.mem z Q ∧ ∀ i j,Rd_entry_d x i r → Rd_entry_d z j r → M.mem j i := by
    by_cases own : Gm_turn_d J false w n
    · obtain ⟨u,su, xu⟩ := reply own
      obtain rfl := hom_state_unique Z sx su
      obtain ⟨v,_,xv⟩ := sig.2.1 x xs
      obtain ⟨edge,vq,rank⟩ := (policy x v xv).2 ⟨xq,xa.mpr own,nb⟩
      obtain rfl := chosen_digit_edge Z arena sig digit sf bv sx xv edge xu ts tz
      exact ⟨vq,rank⟩
    · exact attr.closedInside x xq nb (fun a=>own (xa.mp a)) z zs xz
  obtain ⟨y,ty⟩ := hom_state_exists Z e t c
  have ys := (arena.carrier y).mpr ⟨t,tf,c,cv,.inl ty⟩
  have zy := (hom_pending_edges Z arena tf bv tz).mpr ⟨c,cv,bc,ty⟩
  obtain ⟨yq,drop₂⟩ := attr.closedInside z zq nzb nza y ys zy
  obtain ⟨j,jH,zj⟩ := attr.rank.2.2 z zq
  refine ⟨⟨legal,y,yq,ty⟩,fun x' y' i k sx' ty' xi yk=>?_⟩
  obtain rfl := hom_state_unique Z sx sx'
  obtain rfl := hom_state_unique Z ty ty'
  exact (attr.ordinal.mem (attr.rank.output_mem_of_pairMember xi)).transitive j (drop₁ i j xi zj) k (drop₂ j k zj yk)

#print axioms hom_rank_step
end UltimateL.HODSeat.UBScaleSource
