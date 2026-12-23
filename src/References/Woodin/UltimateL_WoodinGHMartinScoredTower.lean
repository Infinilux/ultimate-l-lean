import UltimateL_WoodinGHMartinWitnessLimit
import UltimateL_WoodinGHMartinStarComplement
import UltimateL_WoodinGHMartinDiagonal
import UltimateL_WoodinGHExactClock

/-! The three actual Martin--Steel payoff clauses at a finite parameter.
A Player II win has its usual internal meaning: every actual play following
the supplied strategy avoids I's payoff set. Strategies are not postulated
to be correct on good plays or on bad plays as separate conditions. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSCut / ghMSCut_m (w δ G k y u) in M :=
  ⟪∃ n ∈ w, Fn0_d(n,δ,u) ∧ u ⊆ y ∧ ¬ rd_entry0_sat_l(k,u,G) ∧
    ∀ j ∈ n, ∀ t, (Fn0_d(j,δ,t) ∧ t ⊆ y) → rd_entry0_sat_l(k,t,G)⟫

set_predicate GhMSCutLex / ghMSCutLex_m (w u v) in M :=
  ⟪u = v ∨ ∃ i ∈ w, GhAgree(i,u,v) ∧ ∃ a b, rd_entry0_sat_l(i,a,u) ∧ rd_entry0_sat_l(i,b,v) ∧ a ∈ b⟫

set_option maxHeartbeats 1800000 in
/-- I plays l, II plays r. B is the set of good strategy codes, Y the
Moschovakis ordinal-norm vector graph, X this stage's test. G reads exactly
the finite input-domain neighbourhood, in the ordered witness alphabet. -/
set_predicate GhMSScore / ghMSScore_m (w B δ Q H T G P Y k X l r) in M using Z, J, Z.1 :=
  ⟪(l ∉ B ∧ r ∈ B) ∨ ((l ∉ B ∧ r ∉ B ∧ ∃ c b u v,
      GhMSLeftWitness(w,δ,Q,H,T,l,c) ∧ GhMSLeftWitness(w,δ,Q,H,T,r,b) ∧
      GhMSCut(w,δ,G,k,c,u) ∧ GhMSCut(w,δ,G,k,b,v) ∧ GhMSCutLex(w,u,v)) ∨
    (l ∈ B ∧ r ∈ B ∧ ∃ g h, rd_entry0_sat_l(l,g,Y) ∧ rd_entry0_sat_l(r,h,Y) ∧
      (∀ i ∈ k, ∀ a b, rd_entry0_sat_l(i,a,g) → rd_entry0_sat_l(i,b,h) → a ⊆ b) ∧
      ∃ z ∈ X, Fn0_d(k,P,z) ∧ z ⊆ h))⟫

/-- Prefix the first n digits of the fixed strategy code to a raw real
played in the comparison game. This uses genuine internal ordinal addition. -/
set_predicate GhMSPaste / ghMSPaste_m (w n σ a x) in M using J :=
  ⟪∀ i ∈ w, ∀ d, rd_entry0_sat_l(i,d,x) ↔
    ((i ∈ n ∧ rd_entry0_sat_l(i,d,σ)) ∨ ∃ j ∈ w,
      Formula.satisfies_isOrdinalAddition_iff(i,n,j) ∧ rd_entry0_sat_l(j,d,a))⟫

set_option maxHeartbeats 2200000 in
/-- I's payoff, complementary to the displayed II score.  L and H are
the real game clock's even and odd clocks, respectively. -/
set_predicate GhMSLost / ghMSLost_m (w R B δ Q D T G P Y n X σ L H r) in M using Z, J, Z.1 :=
  ⟪∃ u ∈ R, ∃ v ∈ R, ∃ x ∈ R, ∃ y ∈ R, Re_d(L,r,u) ∧ Re_d(H,r,v) ∧
    GhMSPaste(w,n,σ,u,x) ∧ GhMSPaste(w,n,σ,v,y) ∧ ¬ GhMSScore(w,B,δ,Q,D,T,G,P,Y,n,X,x,y)⟫

theorem gh_martin_actual_game_payoff (w R B δ Q D T G P Y n X σ L H : M.Domain) :
    ∃ A, ∀ r, M.mem r A ↔ M.mem r R ∧ GhMSLost Z w R B δ Q D T G P Y n X σ L H r := by
  obtainₛ A,read := ⟪r ∈ R | GhMSLost(w,R,B,δ,Q,D,T,G,P,Y,n,X,σ,L,H,r)⟫
  exact ⟨A,read⟩

include Z in
private theorem ms_chosen_same {w P Q D T x y z : M.Domain}
    (hw : M.IsOmega w) (op : M.IsOrdinal P) (pair : M.IsCartesianProduct J Q w P)
    (hy : GhMSLeftWitness Z w P Q D T x y) (hz : GhMSLeftWitness Z w P Q D T x z) : y=z := by
  obtain ⟨b,bl,by'⟩ := hy
  obtain ⟨c,cl,cz⟩ := hz
  obtain rfl := gh_chart_leftmost_unique Z hw op pair bl cl
  exact by'.1.1.1.eq_of_pairMember_iff Z.1 cz.1.1.1 fun i d => (by'.2 i d).trans (cz.2 i d).symm

variable {w B R δ Q H T G P Y a V σ N L A I E O : M.Domain}
    (real : Baire_d J w R) (ord : M.IsOrdinal δ) (op : M.IsOrdinal P)
    (pair : M.IsCartesianProduct J Q w δ) (space : Fseq_space_d J w Q H)
    (codes : Fn0_d w R a) (sf : Fn0_d w w σ) (inB : M.mem σ B)
    (base : ∀ k x, Rd_entry_d k x a → GhAgree k σ x)
    (dual : ∀ x, M.mem x R → (Tp_projection_d J w w Q H T x ↔ ¬ M.mem x B))
    (exhaust : ∀ i r, M.mem i w → Fn0_d i δ r →
      ∃ t, M.mem t w ∧ ∀ k, M.mem k w → M.MemberSubset t k → Rd_entry_d k r G)
    (down : ∀ k i j r u, M.mem k w → M.mem i w → M.mem j w → Fn0_d i δ r →
      Fn0_d j δ u → M.MemberSubset u r → Rd_entry_d k r G → Rd_entry_d k u G)
    (norm : Fn0_d B V Y) (typed : ∀ x y, Rd_entry_d x y Y → Fn0_d w P y)
    (tests : Fn0_d w N L)
    (refined : ∀ k X, Rd_entry_d k X L → ∀ v, M.mem v X → GhWordMeets (M:=M) P A v)
    (score : ∀ k l x y X, M.SuccessorOf l k → Rd_entry_d k x a → Rd_entry_d l y a →
      Rd_entry_d k X L → GhMSScore Z w B δ Q H T G P Y k X y x)

include Z real ord pair space codes sf inB base dual exhaust down tests score in
set_option maxHeartbeats 1800000 in
theorem gh_martin_no_bad_scored_play : ∀ q x, Rd_entry_d q x a → M.mem x B := by
  intro q x qx
  apply Classical.byContradiction
  intro bad
  let hw := real.1
  have ow := hw.isOrdinal K
  have qw := (codes.bound_l qx).1
  have tail : ∀ k, M.mem k w → M.MemberSubset q k → ∀ y, Rd_entry_d k y a → ¬ M.mem y B := by
    apply hw.induction (fun k => M.MemberSubset q k → ∀ y, Rd_entry_d k y a → ¬ M.mem y B)
    · obtainₛ S,rd := ⟪k ∈ w | q ⊆ k → ∀ y, rd_entry0_sat_l(k,y,a) → y ∉ B⟫
      exact ⟨S,rd⟩
    · intro k empty sub y ky
      obtain rfl := Z.1.eq_of_same_members q k (fun d => ⟨sub d,fun h => (empty d h).elim⟩)
      exact (fn0_function_l K codes).1.2 _ _ _ qx ky ▸ bad
    · intro k kw ih l sl ql y ly
      have lw := (codes.bound_l ly).1
      rcases ow.compare_eq_l Z.1 qw lw with rfl | h | h
      · exact (fn0_function_l K codes).1.2 _ _ _ qx ly ▸ bad
      · have qk : M.MemberSubset q k := by
          rcases (sl q).mp h with lt|eq
          · exact (ow.mem kw).transitive.memberSubset lt
          · exact (Z.1.eq_of_same_members q k eq) ▸ fun _ => id
        obtain ⟨v,_,kv⟩ := codes.2.1 k kw
        obtain ⟨X,_,kX⟩ := tests.2.1 k kw
        rcases score k l v y X sl kv ly kX with first | mid | last
        · exact first.1
        · exact mid.1
        · exact (ih qk v kv last.2.1).elim
      · exact (KP.mem_irrefl_d K l (ql l h)).elim
  have hit := gh_martin_leftmost_bad_tail_projects Z hw ord qw exhaust down codes sf base pair space
    (fun k y kw qk ky => (dual y (codes.bound_l ky).2).mpr (tail k kw qk y ky)) (by
      intro k l y z b c kw sl qk ky lz by' cz
      obtain ⟨X,_,kX⟩ := tests.2.1 k kw
      have yn := tail k kw qk y ky
      rcases score k l y z X sl ky lz kX with first | mid | last
      · exact (yn first.2).elim
      · obtain ⟨_,_,c',b',u,v,hc,hb,⟨n,nw,uf,uc,out,_⟩,⟨m,mw,vf,vb,out',_⟩,lex⟩ := mid
        obtain rfl := ms_chosen_same Z hw ord pair hc cz
        obtain rfl := ms_chosen_same Z hw ord pair hb by'
        refine ⟨u,v,⟨n,nw,uf,uc,out⟩,⟨m,mw,vf,vb,out'⟩,?_⟩
        rcases lex with same | ⟨i,iw,pr,d,e,id',ie,lt⟩
        · exact .inl (Z.1.eq_of_same_members _ _ same)
        · exact .inr ⟨i,iw,pr,d,id',fun c ic => (fn0_function_l K vf).1.2 _ _ _ ie ic ▸ lt⟩
      · exact (yn last.2.1).elim)
  exact (dual σ ((real.2 σ).mpr (fn0_function_l K sf))).mp hit inB

include Z real ord op pair space codes sf inB base dual exhaust down norm typed tests refined score in
set_option maxHeartbeats 2000000 in
theorem gh_martin_scored_tower_thread :
    ∃ b, Fn0_d w P b ∧ ∀ n X, M.mem n w → Rd_entry_d n X A →
      ∃ r, M.mem r X ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  have good := gh_martin_no_bad_scored_play Z real ord pair space codes sf inB base dual exhaust down tests score
  have goodCodes : Fn0_d w B a := by
    apply fn0_of_function_l K
    exact ⟨(fn0_function_l K codes).1,(fn0_function_l K codes).2.1,fun k kw =>
      (codes.2.1 k kw).imp (fun x h => ⟨good k x h.2,h.2⟩)⟩
  have win k l x y X (sl : M.SuccessorOf l k) (kx : Rd_entry_d k x a) (ly : Rd_entry_d l y a)
      (kX : Rd_entry_d k X L) :
      ∃ g h, Rd_entry_d y g Y ∧ Rd_entry_d x h Y ∧
        (∀ i, M.mem i k → ∀ d e, Rd_entry_d i d g → Rd_entry_d i e h → M.MemberSubset d e) ∧
        ∃ r, M.mem r X ∧ Fn0_d k P r ∧ M.MemberSubset r h := by
    rcases score k l x y X sl kx ly kX with first | mid | last
    · exact (first.1 (good l y ly)).elim
    · exact (mid.1 (good l y ly)).elim
    · exact last.2.2
  apply gh_martin_thread_of_adjacent_plays Z real.1 op tests refined goodCodes norm typed
  · intro k l x y u v i d e sl kx ly xu yv ik id' ie
    obtain ⟨X,_,kX⟩ := tests.2.1 k (codes.bound_l kx).1
    obtain ⟨g,h,yg,xh,step,_⟩ := win k l x y X sl kx ly kX
    obtain rfl := (fn0_function_l K norm).1.2 _ _ _ xu xh
    obtain rfl := (fn0_function_l K norm).1.2 _ _ _ yv yg
    exact step i ik e d ie id'
  · intro k x v X kx xv kX
    obtain ⟨l,sl,lw⟩ := real.1.1.2 k (codes.bound_l kx).1
    obtain ⟨y,_,ly⟩ := codes.2.1 l lw
    obtain ⟨_,h,_,xh,_,hit⟩ := win k l x y X sl kx ly kX
    exact (fn0_function_l K norm).1.2 _ _ _ xh xv ▸ hit

include Z real ord op pair space codes sf inB base dual exhaust down norm typed tests refined in
set_option maxHeartbeats 2400000 in
/-- Given actual coupled plays of the selected winning strategies, no
separate positive or negative comparison axiom is needed. The hypothesis
contains only real full plays, their clock restrictions, literal pasting
at the shared stem, and the usual game winning/follows predicates. -/
theorem gh_martin_winning_runs_thread
    (runs : ∀ k l x y X, M.SuccessorOf l k → Rd_entry_d k x a → Rd_entry_d l y a → Rd_entry_d k X L →
      ∃ Pay S r u v, (∀ z, M.mem z Pay ↔ M.mem z R ∧ GhMSLost Z w R B δ Q H T G P Y k X σ E O z) ∧
        Gm_win_d J false w R I Pay S ∧ M.mem r R ∧ Gm_follows_d J false w S r ∧
        M.mem u R ∧ M.mem v R ∧ Re_d J E r u ∧ Re_d J O r v ∧
        GhMSPaste Z w k σ u y ∧ GhMSPaste Z w k σ v x) :
    ∃ b, Fn0_d w P b ∧ ∀ n X, M.mem n w → Rd_entry_d n X A →
      ∃ r, M.mem r X ∧ Fn0_d n P r ∧ M.MemberSubset r b := by
  apply gh_martin_scored_tower_thread Z real ord op pair space codes sf inB base dual exhaust down norm typed tests refined
  intro k l x y X sl kx ly kX
  obtain ⟨Pay,S,r,u,v,read,win,rr,follow,ur,vr,ru,rv,py,px⟩ := runs k l x y X sl kx ly kX
  have result := win.2 r rr follow
  exact Classical.byContradiction fun no => result ((read r).mpr ⟨rr,u,ur,v,vr,y,
    (codes.bound_l ly).2,x,(codes.bound_l kx).2,ru,rv,py,px,no⟩)

#print axioms gh_martin_actual_game_payoff
#print axioms gh_martin_no_bad_scored_play
#print axioms gh_martin_scored_tower_thread
#print axioms gh_martin_winning_runs_thread
end UltimateL.Intro.RankMarker
