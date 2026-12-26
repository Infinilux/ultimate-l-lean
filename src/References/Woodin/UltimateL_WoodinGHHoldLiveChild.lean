import UltimateL_WoodinGHHoldExitDerivation

/-! A return always descends to the original existential's child.
If a cross-carrier drop fails, the *same retained rival witness* separates
two assignments in the one returning carrier. No pointwise fixing of the old
assignment and no external induction on the coded tape is assumed. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

/- Truth differs at one strictly smaller instruction *inside W*, after
replacing the same coordinate by the literal same rival witness v. -/
set_option maxHeartbeats 5200000 in
set_predicate GhHoldLive / ghHoldLive_m (f w q x α V U W E D P r u v b) in M using Z, Z.1, J :=
  ⟪∃ m F k g c a t S R Y H G L, GhExitTape(w,q,x,α,V,m,F,k,g) ∧
    Smem_d(c,V,S) ∧ Smem_d(a,U,R) ∧ Smem_d(t,W,Y) ∧
    Seval_d(V,S,E,F,m,H) ∧ Seval_d(U,R,D,F,m,G) ∧ Seval_d(W,Y,P,F,m,L) ∧
    r ∈ m ∧ u ∈ E ∧ ghNegReach_sat_l(w,V,F,k,g,r,u) ∧ ∃ d i j u' b',
    rd_entry0_sat_l(r,d,F) ∧ gh_ex_edge_read(d,i,j) ∧ i ∈ w ∧ j ∈ r ∧
    rd_entry0_sat_l(u,u',f) ∧ v ∈ U ∧ ¬v ∈ V ∧ b ∈ D ∧ b ∈ P ∧ b' ∈ P ∧
    Senv_update_d(u,i,v,b) ∧ Senv_update_d(u',i,v,b') ∧
    Ssat_d(U,R,D,F,m,j,b) ∧ Ssat_d(W,Y,P,F,m,j,b) ∧ ¬ Ssat_d(W,Y,P,F,m,j,b')⟫

variable {w R B C T f q x α X A V U W E D P r u v b : M.Domain}

set_option maxHeartbeats 4900000 in
theorem gh_hold_live_child (hw : M.IsOmega w) (map : GhHullMap Z w T B C f)
    (rc : Rd_closed_d C) (tt : M.TransitiveSet T) (rt : Rd_closed_d T)
    (tb : M.TransitiveSet B) (rb : Rd_closed_d B)
    (base : GhCutFrame Z B w q x α X A)
    (first : GhCutFrame Z C w q x α V E) (third : GhCutFrame Z T w q x α W P)
    (uw : M.MemberSubset U W) (hit : GhHoldAt Z w q x α V U E D r u v b) :
    GhHoldDrop Z w q x α V U W E D P r u ∨
    GhHoldLive Z f w q x α V U W E D P r u v b := by
  classical
  obtain ⟨m,F,k,g,c,a,S,R,H,G,tape,sm,sn,ev,ev',_,_,rm,ue,reach,
    d,i,j,rd,op,iw,jr,vu,vv,up,pos,absent⟩ := hit
  obtain ⟨c₀,S₀,H₀,src⟩ := gh_hold_table Z hw map.1 rc first tape
  obtain ⟨t,Y,L,dst⟩ := gh_hold_table Z hw tt rt third tape
  obtain ⟨_,_,sp,pr,s₀,_⟩ := gh_hold_contents Z src
  obtain ⟨rfl,rfl⟩ := smem_unique_l J Z.1 sm s₀
  obtain ⟨wt,wv,wp,_,s₁,ev₁⟩ := gh_hold_contents Z dst
  have wb := (gh_hold_domain Z base).1
  have mapV := gh_hold_levels Z hw map rc tt rt base first third
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst mapV
  have jm := pr.2.1.1.transitive r rm j jr
  have bd := gh_hold_sat_mem Z pr ev' jm pos
  by_cases yes : Ssat_d J V S E F m r u
  · obtain ⟨z,h,zv,upd,ok⟩ := (ssat_exists_l J Z pr ev rd op ue).mp yes
    exact .inl ⟨m,F,k,g,c,a,t,S,R,Y,H,G,L,tape,sm,sn,s₁,ev,ev',ev₁,rm,ue,reach,
      d,i,j,rd,op,iw,jr,Or.inl ⟨z,zv,h,gh_hold_sat_mem Z pr ev jm ok,upd,ok,absent z zv h upd⟩⟩
  by_cases keep : Ssat_d J W Y P F m j b
  · obtain ⟨_,_,_,_,_,_,emb⟩ := map.2.2.2.2
    obtain ⟨u',_,uu⟩ := emb.1.1.2.2 u (map.1 E sp.1 u ue)
    have u'p := (rows r rm u ue u' uu).1
    have stable := gh_move_stable Z tt rt wt wv wp
    obtain ⟨b',up',_⟩ := senv_update_exists_l J Z (stable u' u'p).1 iw (uw v vu)
    have b'p := (stable u' u'p).2 i iw v (uw v vu) b' up'
    have no : ¬ Ssat_d J W Y P F m j b' := by
      intro ok
      have old := (gh_hold_pullback Z src dst rows rd op ue uu).mpr ⟨v,b',uw v vu,up',ok⟩
      exact yes ((ssat_exists_l J Z pr ev rd op ue).mpr old)
    exact .inr ⟨m,F,k,g,c,a,t,S,R,Y,H,G,L,tape,sm,sn,s₁,ev,ev',ev₁,rm,ue,reach,
      d,i,j,u',b',rd,op,iw,jr,uu,vu,vv,bd,gh_hold_sat_mem Z pr ev₁ jm keep,b'p,
      up,up',pos,keep,no⟩
  exact .inl ⟨m,F,k,g,c,a,t,S,R,Y,H,G,L,tape,sm,sn,s₁,ev,ev',ev₁,rm,ue,reach,
    d,i,j,rd,op,iw,jr,Or.inr ⟨v,vu,b,bd,up,pos,keep⟩⟩

set_option maxHeartbeats 8500000 in
set_predicate GhHoldLiveDescent / ghHoldLiveDescent_m () bound in M using Z, Z.1, K, J :=
  ⟪∀ w B C T f, Formula.satisfies_isOmega_iff(w) → Formula.satisfies_isTransitive_iff(B) →
    rd_closed_sat_l(B) → GhHullMap(w,T,B,C,f) → rd_closed_sat_l(C) →
    Formula.satisfies_isTransitive_iff(T) → rd_closed_sat_l(T) →
    ∀ q x α X A V E U D W P r u v b, GhHoldFrame(B,w,q,x,α,X,A) →
      GhHoldFrame(C,w,q,x,α,V,E) → GhHoldFrame(T,w,q,x,α,W,P) →
      U ⊆ W → GhHoldAt(w,q,x,α,V,U,E,D,r,u,v,b) →
        GhHoldDrop(w,q,x,α,V,U,W,E,D,P,r,u) ∨ GhHoldLive(f,w,q,x,α,V,U,W,E,D,P,r,u,v,b)⟫

noncomputable def ghHoldLiveDescentSentence : Sentence :=
  Sentence.ofFormula ghHoldLiveDescent_m ghHoldLiveDescent_m_freeClosed

set_option maxHeartbeats 4600000 in
theorem gh_hold_live_derivation : Derives ZF ghHoldLiveDescentSentence := by
  apply FirstOrderSemantics.complete_l (complete_ext .extensionality)
  intro N Z env
  apply (ghHoldLiveDescent_sat_l Z (⟨Fin.elim0,env⟩ : Env N 0)).mpr
  intro w B C T f hw tb rb map rc tt rt q x α X A V E U D W P r u v b base src dst uw hit
  exact gh_hold_live_child Z hw map rc tt rt tb rb ((gh_hold_frame Z hw rb tb).mp base)
    ((gh_hold_frame Z hw rc map.1).mp src) ((gh_hold_frame Z hw rt tt).mp dst) uw hit

#print axioms gh_hold_live_derivation

#print axioms gh_hold_live_child
end UltimateL.Intro.RankMarker
