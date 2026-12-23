import UltimateL_WoodinGHMartinProjectionResponse
import UltimateL_WoodinGHMartinZeroRow
import UltimateL_WoodinGHMartinNestedBadScore

/-! Transfer an actual old winning strategy to the longer-stage game.
The response is a set of the model on the original game clock. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge UltimateL.Intro.Category
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R I e k l D D' Q H π C δ A W T G η Y ρ E O X X' : M.Domain}

private theorem same_head {n s x u : M.Domain} (real : Baire_d J w R)
    (nw : M.mem n w) (p : GhMSPaste Z w n s u x) : GhAgree (M:=M) n s x := by
  intro i inn a
  have iw := real.1.transitive K n nw i inn
  refine ⟨fun h => (p i iw a).mpr (.inl ⟨inn,h⟩),fun h => ?_⟩
  rcases (p i iw a).mp h with t|⟨j,jw,add,_⟩
  · exact t.2
  · rcases ZF.ordinalAddition_left_eq_or_mem Z J ((real.1.isOrdinal K).mem jw) add with eq|lt
    · exact (KP.mem_irrefl_d K i (eq ▸ inn)).elim
    · exact (KP.mem_irrefl_d K n (((real.1.isOrdinal K).mem nw).transitive i inn n lt)).elim

set_option maxHeartbeats 2500000 in
theorem gh_martin_project_ballot_win (real : Baire_d J w R) (fs : Fseq_space_d J w w I)
    (enum : M.IsSetBijectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (clock : GhExactClock Z w E O) (data : GhMSNestedMap Z w R I e k l D D' Q H π)
    (kw : M.mem k w) (lw : M.mem l w) (kl : M.MemberSubset k l) (rf : Fn0_d w w ρ)
    (transport : ∀ σ φ τ, M.mem σ R → M.mem φ R → M.mem τ R →
      (∀ p q a b, Rd_entry_d p q π → M.mem a R → M.mem b R →
        GhMSEval (M:=M) w e φ p a → GhMSEval (M:=M) w e τ q b → a=b) →
      (∀ q a b, M.mem q R → (¬∃ p, Rd_entry_d p q π) → M.mem a R → M.mem b R →
        GhMSEval (M:=M) w e σ q a → GhMSEval (M:=M) w e τ q b → a=b) →
      GhMSScore Z w C δ A W T G η Y k X σ φ → GhMSScore Z w C δ A W T G η Y l X' σ τ)
    (old : GhMartinBallot Z w R C δ A W T G η Y k ρ E O I X) :
    GhMartinBallot Z w R C δ A W T G η Y l ρ E O I X' := by
  have fn {x} (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  obtain ⟨g,reply,score⟩ := gh_martin_defense Z real fs clock old
  obtain ⟨f,ff,read,fixes,causal⟩ := gh_martin_full_splice_reply Z real fs enum mono data kw lw reply
  obtain ⟨h,hf,play,lip⟩ := gh_martin_cylinder_response Z real lw rf ff (fun x y _ xy _ => fixes x y xy) causal
  obtain ⟨S,strategy,follows⟩ := gh_martin_real_response_strategy Z real fs clock hf lip
  obtain ⟨pay,payoff⟩ := gh_martin_actual_game_payoff Z w R C δ A W T G η Y l X' ρ E O
  refine ⟨pay,S,payoff,strategy,?_⟩
  intro r rr obey lose
  obtain ⟨_,u,_,v,_,x,xr,y,yr,ru,rv,ux,vy,bad⟩ := (payoff r).mp lose
  obtain ⟨_,_,x',xr',y',yr',ux',xy,vy'⟩ := (play u v).mp (follows r u v rr ru rv obey)
  have ex := gh_martin_paste_unique Z (fn xr') (fn xr) ux' ux
  have ey := gh_martin_paste_unique Z (fn yr') (fn yr) vy' vy
  have xy' : Rd_entry_d x y f := ex ▸ ey ▸ xy
  obtain ⟨_,_,φ,φr,⟨a,_,b,_,ax,ab,bφ⟩,label⟩ := (read x y).mp xy'
  have stem : GhAgree (M:=M) k ρ x := fun i ik => same_head Z real lw ux i (kl i ik)
  have sw {v t : M.Domain} := (gh_ms_paste_same_stem (w:=w) (x:=v) (y:=t) Z stem)
  have win := score a b ab x φ ⟨xr,(sw (v:=a) (t:=x)).mpr ax⟩ ⟨φr,(sw (v:=b) (t:=φ)).mpr bφ⟩
  obtain ⟨τ,tf,_,lab,inside,outside⟩ := gh_martin_nested_splice Z real fs enum data lw (fn xr) (fn φr) (same_head Z real kw bφ)
  have eq : τ=y := by
    apply Fn0_d.ext_l Z.1 tf (fn yr)
    intro i iw
    obtain ⟨t,_,ti⟩ := enum.2 i iw
    obtain ⟨b,_,ib⟩ := tf.2.1 i iw
    exact ⟨b,ib,(label t i b ti).mpr ((lab t i b ti).mp ib)⟩
  exact bad (transport x φ y xr φr yr (eq ▸ inside) (eq ▸ outside) win)

#print axioms gh_martin_project_ballot_win
end UltimateL.Intro.RankMarker
