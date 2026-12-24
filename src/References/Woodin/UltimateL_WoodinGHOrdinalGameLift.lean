import UltimateL_WoodinGHMartinTwoSuslin
import UltimateL_WoodinGHLocalFlip

/-! Homogeneous presentations tailored to an ordinal game. The completeness
bound is chosen *after* the move alphabet. Every positive run lifts to a
single full measure projecting to the finite ballots and concentrating on
actual witnesses, not just on each of their finite sections separately. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhOrdinalGameLift (w α B : M.Domain) where
  κ : M.Domain
  p : M.Domain
  I : M.Domain
  V : M.Domain
  A : M.Domain
  D : M.Domain
  H : M.Domain
  S : M.Domain
  wk : M.mem w κ
  ak : M.mem α κ
  op : M.IsOrdinal p
  index : Fseq_space_d J w w I
  table : Fn0_d I V A
  prod : M.IsCartesianProduct J D w p
  space : Fseq_space_d J w D H
  tree : Tree_d H S
  measures : ∀ s n U, M.mem n w → Fn0_d n w s → Rd_entry_d s U A →
    ∃ X, Rq_words_d n p X ∧ Maximal_d (ℳ := M) X U ∧ Ed_complete_d κ X U
  sound : ∀ x, Fn0_d w w x → Tp_projection_d J w w D H S x → M.mem x B
  lift : ∀ x, Fn0_d w w x → M.mem x B → ∀ N, GhAt (M := M) w x A N →
    Nonempty (GhFullBranchLift w p D H S x N κ)

set_option maxHeartbeats 2100000 in
theorem gh_ordinal_game_lift_of_dual {w α R θ B E : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (alt : M.mem α θ) (neg : ∀ x, M.mem x E ↔ M.mem x R ∧ ¬ M.mem x B)
    (dual : GhPresented Z w R θ E) :
    Nonempty (GhOrdinalGameLift Z w α B) := by
  obtain ⟨P,pt,I,F,index,input,readE⟩ := dual
  obtain ⟨C,tab⟩ := input.1
  have hw := real.1
  have ord := th.1.mem pt
  have bound : ∃ ν, M.mem ν θ ∧ M.mem P ν ∧ M.mem α ν ∧ M.mem w ν := by
    obtain ⟨ν,_,pv,wv,vt,_⟩ := gh_reflecting_ranks Z real th pt P
    obtain ⟨η,_,ae,we,et,_⟩ := gh_reflecting_ranks Z real th alt α
    rcases th.1.compare_eq_l Z.1 vt et with eq|ve|ev
    · exact ⟨ν,vt,pv,eq.symm ▸ ae,wv⟩
    · exact ⟨η,et,(th.1.mem et).transitive ν ve P pv,ae,we⟩
    · exact ⟨ν,vt,pv,(th.1.mem vt).transitive η ev α ae,wv⟩
  obtain ⟨ν,vt,pv,av,wv⟩ := bound
  obtain ⟨κ,vk,_,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have pk := ok.transitive ν vk P pv
  have ak := ok.transitive ν vk α av
  obtain ⟨p,op,alpha⟩ := gh_alphabet Z hw wk index tab dc ok input.2.1
  obtainₛ Q,pair := ⟪w × P⟫ using J
  obtain ⟨H,space⟩ := ZF.fseq_space_exists_l J Z hw Q
  have ow := od_ordinal_l Z (hw.isOrdinal K)
  have oi := gh_words_od Z hw ow index
  have oP := od_ordinal_l Z ord
  have oQ := (ob_ordinal_parameter_l Z (hw.isOrdinal K)).mp
    (ob_product_l Z w (ob_parameter_l Z w) (ob_ordinal_l Z w ord) pair)
  have oh := gh_words_od Z hw oQ space
  obtainₛ D,prod := ⟪w × p⟫ using J
  obtain ⟨G,gs⟩ := ZF.fseq_space_exists_l J Z hw D
  obtain ⟨S,st,label⟩ := gh_label_tree Z w P κ Q H F p D G
  obtain ⟨_,L,lf,_,src⟩ := gh_sources Z hw ok index oi oP oQ oh
  obtain ⟨_,J₀,ef,maps⟩ := gh_plain_maps Z hw wk index tab alpha (T := H) (Q := Q)
  have assign := gh_stage_assignments Z hw wk reg weak ord pk index tab alpha src maps lf ef
  obtain ⟨V,A,af,_,read⟩ := gh_club_table Z hw wk reg assign
  refine ⟨⟨κ,p,I,V,A,D,G,S,wk,ak,op,index,af,prod,gs,st,?_,?_,?_⟩⟩
  · intro s n U _ sf su
    exact gh_club_row_measure Z hw wk reg assign sf ((read s U).mp su).2
  · intro x xf xp
    apply Classical.byContradiction
    intro miss
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    have yes := ((readE x).mp ((neg x).mpr ⟨xr,miss⟩)).2
    obtain ⟨N,nf,r⟩ := gh_normalized_prefix_tower Z hw index tab xf
    exact gh_bare_sound Z hw dc pair space input.2.1 nf xf r (input.2.2 x xf N r)
      ((gh_accept_iff r).mp yes) prod gs label xp
  · intro x xf hit N r
    have xr := (real.2 x).mpr (fn0_function_l K xf)
    obtain ⟨M₀,mf,q⟩ := gh_normalized_prefix_tower Z hw index tab xf
    have filters n U (nu : Rd_entry_d n U M₀) :
        ∃ X, Rq_words_d n P X ∧ IsFilter_d (ℳ := M) X U := by
      obtain ⟨nw,s,sf,_,su⟩ := (q n U).mp nu
      obtain ⟨X,xs,u,_⟩ := input.2.1 s n U nw sf su
      exact ⟨X,xs,u.1⟩
    have noThread : ¬ GhJointThread (M := M) w P M₀ := fun t =>
      ((neg x).mp ((readE x).mpr ⟨xr,(gh_accept_iff q).mpr t⟩)).2 hit
    obtain ⟨T,tree,along,no⟩ := gh_failed_tree Z hw mf filters (input.2.2 x xf M₀ q)
      pair space xf q noThread
    exact (gh_thin_lift Z hw wk reg weak ord pk index tab alpha src maps along assign tree xf
      pair space prod gs label no read r).2

/-- No bound on either input alphabet is required. -/
theorem gh_ordinal_game_lift {w α R θ B : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (alt : M.mem α θ) (two : GhTwoSuslin Z w R B) :
    Nonempty (GhOrdinalGameLift Z w α B) := by
  obtain ⟨sub,E,P,Q,neg,po,pos,qo,dual⟩ := two
  have rev : GhTwoSuslin Z w R E := by
    refine ⟨fun x xe => ((neg x).mp xe).1,B,Q,P,?_,qo,dual,po,pos⟩
    intro x
    refine ⟨fun xb => ⟨sub x xb,fun xe => ((neg x).mp xe).2 xb⟩,?_⟩
    intro h
    apply Classical.byContradiction
    intro miss
    exact h.2 ((neg x).mpr ⟨h.1,miss⟩)
  exact gh_ordinal_game_lift_of_dual Z real ad dc th alt neg
    (gh_martin_two_suslin Z real ad dc th rev).1

#print axioms gh_ordinal_game_lift_of_dual
#print axioms gh_ordinal_game_lift
end UltimateL.Intro.RankMarker
