import OrdGameTrace
import UltimateL_WoodinGHMartinTwoSuslin
namespace UltimateL.RouteOrdGame
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)


open UltimateL.Intro.WeakCollapse
/- The same-tree padding proof is the private enlarge_tree_alphabet proof
of UltimateL_WoodinPointwiseODScale, made explicit for ordinal games. -/
include Z in
theorem widen_tree_alphabet {w κ Λ Q Y F G T : M.Domain} (hw : M.IsOmega w)
    (sub : M.MemberSubset κ Λ) (p : M.IsCartesianProduct J Q w κ)
    (q : M.IsCartesianProduct J Y w Λ)
    (fs : Fseq_space_d J w Q F) (gs : Fseq_space_d J w Y G) (tree : Tree_d F T) :
    Tree_d G T ∧ ∀ x, Tp_projection_d J w w Y G T x ↔ Tp_projection_d J w w Q F T x := by
  have xy : M.MemberSubset Q Y := fun a ha => (q a).mpr (by
    obtain ⟨i,iw,j,jk,pair⟩ := (p a).mp ha
    exact ⟨i,iw,j,sub j jk,pair⟩)
  have fg := ds_nodes_mono_l J xy fs gs
  have move {s n} (sf : M.IsSetFunctionFromTo J s n Q) : M.IsSetFunctionFromTo J s n Y :=
    ⟨sf.1,sf.2.1,fun i hi => (sf.2.2 i hi).imp fun a h => ⟨xy a h.1,h.2⟩⟩
  have into {s t n m} (sf : M.IsSetFunctionFromTo J s n Y) (tf : M.IsSetFunctionFromTo J t m Q)
      (st : M.MemberSubset s t) : M.IsSetFunctionFromTo J s n Q := by
    refine ⟨sf.1,sf.2.1,fun i hi => (sf.2.2 i hi).imp fun a h => ⟨?_,h.2⟩⟩
    obtain ⟨k,pr,ks⟩ := h.2
    exact tf.output_mem_of_pairMember ⟨k,pr,st k ks⟩
  refine ⟨⟨fun s st => fg s (tree.1 s st),fun t tt s sg st => ?_⟩,fun x => ⟨?_,?_⟩⟩
  · obtain ⟨n,nw,sf⟩ := (gs s).mp sg
    obtain ⟨m,_,tf⟩ := (fs t).mp (tree.1 t tt)
    exact tree.2 t tt s ((fs s).mpr ⟨n,nw,into sf tf st⟩) st
  · rintro ⟨b,bf,bt,l⟩
    have bound {i a} (ia : Rd_entry_d i a b) : M.mem a Q := by
      obtain ⟨n,suc,nw⟩ := hw.1.2 i (bf.input_mem_of_pairMember ia)
      obtain ⟨t,tf,rt,_⟩ := ds_prefix_l J Z hw bf nw
      have tb := (ds_restrict_iff_l J tf bf.1).mp rt
      have tt := bt t ((gs t).mpr ⟨n,nw,tf⟩) tb
      obtain ⟨m,_,ft⟩ := (fs t).mp (tree.1 t tt)
      exact ft.output_mem_of_pairMember ((rt.2 i a).mpr ⟨suc.predecessor_mem,ia⟩)
    refine ⟨b,⟨bf.1,bf.2.1,fun i iw => (bf.2.2 i iw).imp fun a h => ⟨bound h.2,h.2⟩⟩,?_,l⟩
    exact fun t tf tb => bt t (fg t tf) tb
  · rintro ⟨b,bf,bt,l⟩
    refine ⟨b,move bf,?_,l⟩
    intro t tg tb
    obtain ⟨n,nw,tf⟩ := (gs t).mp tg
    exact bt t ((fs t).mpr ⟨n,nw,into tf bf tb⟩) tb


theorem ordinal_positive_mono {w α β A : M.Domain} (hw : M.IsOmega w) (sub : M.MemberSubset α β)
    (pos : GhOrdinaryProjection Z w α A) : GhOrdinaryProjection Z w β A := by
  obtain ⟨Q,F,T,pr,fs,t,law⟩ := pos
  obtain ⟨Y,py⟩ := ZF.exists_cartesianProduct Z J w β
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw Y
  obtain ⟨tree,all⟩ := widen_tree_alphabet Z hw sub pr py fs gs t
  exact ⟨Y,G,T,py,gs,tree,fun x fx=>(all x).trans (law x fx)⟩

theorem common_tree_above_moves {w R θ γ A : M.Domain} (real : Baire_d J w R) (th : Theta J R θ)
    (g : M.mem γ θ) (scs : GhTwoSuslin Z w R A) :
    ∃ κ D,M.mem γ κ ∧ M.mem κ θ ∧ Cm_d R A D ∧
      GhOrdinaryProjection Z w κ A ∧ GhOrdinaryProjection Z w κ D := by
  obtain ⟨_,D,p,q,neg,op,pos,oq,dual⟩ := scs
  obtain ⟨P₁,pt,pos₁⟩ := gh_small_suslin_projection Z real th op pos
  obtain ⟨P₂,qt,pos₂⟩ := gh_small_suslin_projection Z real th oq dual
  have merge {a b : M.Domain} (at' : M.mem a θ) (bt : M.mem b θ) : ∃ t,M.mem t θ ∧ M.mem a t ∧ M.mem b t := by
    have lim := gh_theta_limit Z real th
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (th.1.mem at') (th.1.mem bt) with eq|ab|ba
    · obtain ⟨t,tt,bt'⟩ := lim.2.2 b bt
      exact ⟨t,tt,eq ▸ bt',bt'⟩
    · obtain ⟨t,tt,bt'⟩ := lim.2.2 b bt
      exact ⟨t,tt,(th.1.mem tt).transitive b bt' a ab,bt'⟩
    · obtain ⟨t,tt,at₁⟩ := lim.2.2 a at'
      exact ⟨t,tt,at₁,(th.1.mem tt).transitive a at₁ b ba⟩
  obtain ⟨m,mt,pm,qm⟩ := merge pt qt
  obtain ⟨κ,kt,mk,gk⟩ := merge mt g
  have ok := th.1.mem kt
  exact ⟨κ,D,gk,kt,neg,
    ordinal_positive_mono Z real.1 (ok.transitive.memberSubset (ok.transitive m mk _ pm)) pos₁,
    ordinal_positive_mono Z real.1 (ok.transitive.memberSubset (ok.transitive m mk _ qm)) pos₂⟩

/-- Factor the analytic core into precisely cofinality of Strong below
Theta and the single-game theorem for γ<κ<λ at one common κ.
This does not postulate or define unproved mathematical results. -/
theorem scs_games_of_common_alphabet_partition {w R θ : M.Domain}
    (real : Baire_d J w R) (th : Theta J R θ) (Strong : M.Domain → Prop)
    (cofinal : ∀ κ, M.mem κ θ → ∃ Λ, M.mem κ Λ ∧ M.mem Λ θ ∧ Strong Λ)
    (localGame : ∀ γ κ Λ,M.mem γ κ → M.mem κ Λ → M.mem Λ θ → Strong Λ →
      ∀ A D,M.MemberSubset A R → Cm_d R A D → GhOrdinaryProjection Z w κ A → GhOrdinaryProjection Z w κ D →
       ∀ U,M.IsFunctionSpace J U w γ → ∀ F,Fseq_space_d J w γ F →
       ∀ π,Fn0_d U R π → OrdContinuous w γ U R π →
        ∃ b : Bool,∃ σ,OrdWinner Z b w γ F σ (PullPay π A)) : ScsOrdinalGames Z w R θ := by
  intro γ gt A scs U ru F fin π fn cont
  obtain ⟨κ,D,gk,kt,neg,pos,dual⟩ := common_tree_above_moves Z real th gt scs
  obtain ⟨Λ,kl,lt',sl⟩ := cofinal κ kt
  exact localGame γ κ Λ gk kl lt' sl A D scs.1 neg pos dual U ru F fin π fn cont

#print axioms common_tree_above_moves
#print axioms scs_games_of_common_alphabet_partition
end UltimateL.RouteOrdGame
