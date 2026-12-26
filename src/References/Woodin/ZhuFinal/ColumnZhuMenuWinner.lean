import ColumnZhuMenuPayoffLocal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Sealing UltimateL.RouteOrdGame InnerModel.Relative
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 5000000

structure MenuComponent (w R η F FA i : M.Domain) where
  A : M.Domain
  δ : M.Domain
  C : M.Domain
  B : M.Domain
  L : M.Domain
  z : M.Domain
  E : M.Domain
  T : M.Domain
  row : Rd_entry_d i A FA
  packet : VpMenuPacket F i δ C B L z E T
  sub : M.MemberSubset δ η
  non : ∃ y,M.mem y A
  zd : M.mem z δ
  digits : ∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m
  system : ∀ H σ,Fseq_space_d J w δ H → M.IsSetFunctionFromTo J σ H δ →
    ∀ y,M.mem y A → ∃ P' e,M.MemberSubset P' δ ∧ M.IsSetFunctionFromTo J e w P' ∧
      M.IsSetSurjectiveOnto J e w P' ∧
      (∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ →
        (∀ t,VpRange h t → M.mem t P') → M.mem q P') ∧
      VpGameGood R A C B L z E T P' ∧ VpGameOutput C B L z E T P' y

include Z in
theorem vp_menu_component_play {b : Bool} {w R η F FA i H τ y : M.Domain}
    (hw : M.IsOmega w) (c : MenuComponent Z w R η F FA i)
    (hs : Fseq_space_d J w c.δ H) (tf : M.IsSetFunctionFromTo J τ H c.δ)
    (ya : M.mem y c.A) :
    ∃ f P,Fn0_d w c.δ f ∧ Gm_follows_d J b w τ f ∧
      VpPlayRange (M:=M) w f P ∧ VpGameGood R c.A c.C c.B c.L c.z c.E c.T P ∧
      VpGameOutput c.C c.B c.L c.z c.E c.T P y := by
  obtain ⟨P,e,ps,ef,eo,cl,good,out⟩ := c.system H τ hs tf y ya
  have closed s n q (nw : M.mem n w) (sf : M.IsSetFunctionFromTo J s n P) (sq : Rd_entry_d s q τ) :
      M.mem q P :=
    cl s ((hs s).mpr ⟨n,nw,vp_menu_widen Z sf ps⟩) q sq
      (fun t ⟨i,it⟩=>sf.output_mem_of_pairMember it)
  obtain ⟨f,ff,follow,range⟩ := vp_closed_range_play Z (b:=b) hw hs tf ps ef eo closed
  exact ⟨f,P,ff,follow,range,good,out⟩

/-- The actual ordinal game winner for the global-union test must be I.
Its ONE shifted strategy works on every actual component without
selecting a strategy independently at the ordinal-indexed rows. -/
theorem vp_menu_winner_uniform {w R η I F FA V Y H o one d : M.Domain}
    (hw : M.IsOmega w) (fs : Fseq_space_d J w η H)
    (empty : ∀ x,¬ M.mem x o) (ow : M.mem o w) (so : M.SuccessorOf one o)
    (ff : M.IsSetFunctionFromTo J F I V) (dη : M.mem d η)
    (Isub : M.MemberSubset I η)
    (source : ∀ i,M.mem i I → Nonempty (MenuComponent Z w R η F FA i))
    (target : ∀ i,M.mem i I → ∀ c : MenuComponent Z w R η F FA i,M.MemberSubset c.A Y)
    (det : ∃ b σ,OrdWinner Z b w η H σ (VpMenuPlayGood Z w R Y I F one)) :
    ∃ σ₁, M.IsSetFunctionFromTo J σ₁ H η ∧
      ∀ i,M.mem i I → ∀ c : MenuComponent Z w R η F FA i,
        ∃ K τ,VpMenuLocalStrategy Z w c.δ o i σ₁ c.z K τ ∧
          ∀ f,Fn0_d w c.δ f → Gm_follows_d J true w τ f →
            VpPlayGood w R Y c.C c.B c.L c.z c.E c.T f := by
  obtain ⟨b,σ,win⟩ := det
  obtain ⟨s,sf,sub⟩ := total_strategy_on_alphabet Z win.1 dη
  have win' g (gf : Fn0_d w η g) (fol : Gm_follows_d J b w s g) :=
    win.2 g gf (UltimateL.HODSeat.RelativeDegree.Vopenka.Strong.vp_follows_original Z hw fs win.1 sf sub gf fol)
  obtain ⟨a,σ₁,aη,sf₁,first,read₁⟩ := vp_menu_first_shift Z (b:=b) hw fs empty dη sf
  cases b
  · have oh := (fs o).mpr ⟨o,ow,ds_empty_fun_l J empty⟩
    obtain ⟨i,iη,oi⟩ := sf₁.2.2 o oh
    by_cases ii : M.mem i I
    · obtain ⟨c⟩ := source i ii
      have law := vp_menu_payoff_local Z (η:=η) (R:=R) (Y:=Y) (a:=a) hw empty ow so ff ii c.packet
      obtain ⟨K,τ,kc,localWin⟩ := vp_menu_local_win Z hw fs empty aη iη sf₁ first (fun _=>oi)
        read₁ _ win' law c.sub c.zd
      obtain ⟨y,ya⟩ := c.non
      obtain ⟨f,P,fn,fol,pr,good,_⟩ := vp_menu_component_play Z (b:=false) hw c kc.1 kc.2.1 ya
      have goalGood : VpPlayGood w R Y c.C c.B c.L c.z c.E c.T f :=
        ⟨P,pr,fun y yr out=>target i ii c y (good y yr out)⟩
      exact ((localWin f fn fol) goalGood).elim
    · obtain ⟨σ₂,sf₂,_,lift⟩ := vp_menu_second_shift Z hw fs empty aη iη sf₁ first (fun _=>oi) read₁
      obtain ⟨p,pf,_⟩ := fn0_constant_l K (A:=w) dη
      obtain ⟨tail,tf,fol,_⟩ := arena_battle Z false hw fs sf₂ (fn0_function_l K pf)
      obtain ⟨q,g,_,gf,cq,cg,gfol⟩ := lift tail (fn0_of_function_l K tf) fol
      have os := (vp_menu_two_cons_read Z hw empty ow so cq cg).2.1
      exact ((win' g gf gfol) (vp_menu_play_invalid Z (fn0_function_l K gf) (R:=R) (Y:=Y) (F:=F) os ii)).elim
  · refine ⟨σ₁,sf₁,fun i ii c=>?_⟩
    have law := vp_menu_payoff_local Z (η:=η) (R:=R) (Y:=Y) (a:=a) hw empty ow so ff ii c.packet
    exact vp_menu_local_win Z hw fs empty aη (Isub i ii) sf₁ first (fun h=>Bool.noConfusion h)
      read₁ _ win' law c.sub c.zd

#print axioms vp_menu_component_play
#print axioms vp_menu_winner_uniform
end UltimateL.RouteCol

