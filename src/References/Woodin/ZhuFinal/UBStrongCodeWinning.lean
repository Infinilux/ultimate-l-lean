import UBStrongCodeOrdinalSystem
import ColumnVpGameDetermined
import ColumnVpClosedPlay
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2400000

/-- A play following a total extension of the original strategy
also follows the original strategy, on every internally finite
prefix of its own turns. -/
theorem vp_follows_original {w δ H σ τ r : M.Domain} {b : Bool}
    (hw : M.IsOmega w) (Hf : Fseq_space_d J w δ H)
    (strat : Gm_strategy_d J b w δ H σ)
    (τf : M.IsSetFunctionFromTo J τ H δ) (sub : M.MemberSubset σ τ)
    (rf : Fn0_d w δ r) (follow : Gm_follows_d J b w τ r) :
    Gm_follows_d J b w σ r := by
  obtain ⟨O,own,fn⟩ := strat
  have σf := fn0_function_l K fn
  have rf' := fn0_function_l K rf
  intro n nw turn s cut a na
  obtain ⟨t,tf,rest,_⟩ := ds_prefix_l J Z hw rf' nw
  have eq := cut.eq Z.1 rest
  subst s
  have tH := (Hf t).mpr ⟨n,nw,tf⟩
  have tO := (own t).mpr ⟨tH,n,nw,fn0_of_function_l K tf,turn⟩
  obtain ⟨q,_,tq⟩ := σf.2.2 t tO
  have tq' : Rd_entry_d t q τ := by obtain ⟨p,ptq,pσ⟩ := tq; exact ⟨p,ptq,sub p pσ⟩
  exact τf.1.2 t q a tq' (follow n nw turn t rest a na) ▸ tq

/-- The abstract ordinal system supplies a literal good play
following either player's prescribed strategy, witnessing every
fixed y in the real payoff A. -/
theorem vp_system_good_play {w δ R A C B L z E T H σ y : M.Domain} {b : Bool}
    (hw : M.IsOmega w) (zδ : M.mem z δ) (Hf : Fseq_space_d J w δ H)
    (strat : Gm_strategy_d J b w δ H σ) (ya : M.mem y A)
    (sys : ∀ τ,M.IsSetFunctionFromTo J τ H δ → ∀ y,M.mem y A → ∃ P e,
      M.MemberSubset P δ ∧ M.IsSetFunctionFromTo J e w P ∧ M.IsSetSurjectiveOnto J e w P ∧
      (∀ h,M.mem h H → ∀ q,Rd_entry_d h q τ → (∀ t,VpRange h t → M.mem t P) → M.mem q P) ∧
      VpGameGood R A C B L z E T P ∧ VpGameOutput C B L z E T P y) :
    ∃ r P,Fn0_d w δ r ∧ Gm_follows_d J b w σ r ∧ VpPlayRange w r P ∧
      VpGameGood R A C B L z E T P ∧ VpGameOutput C B L z E T P y := by
  obtain ⟨τ,τf,σsub⟩ := total_strategy_on_alphabet Z strat zδ
  obtain ⟨P,e,ps,ef,eo,cl,good,out⟩ := sys τ τf y ya
  have closed s n q (nw : M.mem n w) (sf : M.IsSetFunctionFromTo J s n P) (sq : Rd_entry_d s q τ) :
      M.mem q P := by
    have sf' : M.IsSetFunctionFromTo J s n δ := ⟨sf.1,sf.2.1,fun i in'=>by
      obtain ⟨t,tp,it⟩ := sf.2.2 i in'
      exact ⟨t,ps t tp,it⟩⟩
    exact cl s ((Hf s).mpr ⟨n,nw,sf'⟩) q sq (fun t ⟨i,it⟩=>sf.output_mem_of_pairMember it)
  obtain ⟨r,rf,follow,range⟩ := vp_closed_range_play Z (b:=b) hw Hf τf ps ef eo closed
  exact ⟨r,P,rf,vp_follows_original Z hw Hf strat τf σsub rf follow,range,good,out⟩

/-- Actual determinacy rules out player II using the nonmaximal
ordinal system. It supplies an actual winning strategy for I and
the direct per-real coverage by its own actual plays. -/
theorem vp_nonmaximal_winning_I {w R θ o S P A : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (theta : Theta J R θ)
    (det : ∀ δ,M.mem δ θ → OrdinalPullbackDetAt Z w δ R)
    (empty : ∀ z,¬ M.mem z o)
    (sord : ∀ a,M.mem a S → M.IsOrdinal a) (pord : ∀ a,M.mem a P → M.IsOrdinal a)
    (no : ¬ ∃ c,M.mem c R ∧ ∀ x,M.mem x R → RelLe (M:=M) o c x → RelativeIncl (M:=M) R P S x)
    (sub : M.MemberSubset A R) (non : ∃ y,M.mem y A)
    (φ : Formula 1 2) (closed : φ.FreeClosed)
    (pay : ∀ y,M.mem y R → (M.mem y A ↔
      Formula.satisfies (⟨fun i=>[S,y].get i,fun _=>S⟩ : Env M 2) (vpPay_m φ))) :
    ∃ δ C B L z E T H σ,M.IsOrdinal δ ∧ M.mem δ θ ∧ M.mem z δ ∧
      (∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m) ∧
      Fseq_space_d J w δ H ∧ OrdWinner Z true w δ H σ (VpPlayGood w R A C B L z E T) ∧
      ∀ y,M.mem y A → ∃ r P,Fn0_d w δ r ∧ Gm_follows_d J true w σ r ∧
        VpPlayRange w r P ∧ VpGameOutput C B L z E T P y := by
  obtain ⟨δ,C,B,L,z,E,T,oδ,δθ,zδ,digits,system⟩ :=
    vp_nonmaximal_ordinal_system Z real ad dc theta empty sord pord no sub non φ closed pay
  obtain ⟨H,Hf⟩ := ZF.fseq_space_exists_l J Z real.1 δ
  obtain ⟨b,σ,win⟩ := vp_game_determined Z real Hf (det δ δθ) (fun p k pk=>by obtain ⟨n,m,nw,mw,pair⟩ := digits p k pk; exact ⟨n,nw,m,mw,pair⟩) (T:=T) (C:=C) (B:=B)
    (L:=L) (z:=z) (E:=E) (A:=A)
  have sys τ (τf : M.IsSetFunctionFromTo J τ H δ) y (ya : M.mem y A) := system H τ Hf τf y ya
  cases b
  · obtain ⟨y0,y0a⟩ := non
    obtain ⟨r,P,rf,follow,range,good,out⟩ := vp_system_good_play Z real.1 zδ Hf win.1 y0a
      (C:=C) (B:=B) (L:=L) (E:=E) (T:=T) (R:=R) sys
    exact (win.2 r rf follow ⟨P,range,good⟩).elim
  · refine ⟨δ,C,B,L,z,E,T,H,σ,oδ,δθ,zδ,digits,Hf,win,fun y ya=>?_⟩
    obtain ⟨r,P,rf,follow,range,good,out⟩ := vp_system_good_play Z real.1 zδ Hf win.1 ya
      (C:=C) (B:=B) (L:=L) (E:=E) (T:=T) (R:=R) sys
    exact ⟨r,P,rf,follow,range,out⟩

#print axioms vp_nonmaximal_winning_I
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
