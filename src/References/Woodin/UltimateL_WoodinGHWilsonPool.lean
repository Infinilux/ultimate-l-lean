import UltimateL_WoodinGHPlayStart

/-! The countable-pool argument of Woodin, as described by
Trevor Wilson (MathOverflow 102868). Two fixed ordinal quotients
replace the simultaneous choice of winning strategies. The real
cover of the measures is retained explicitly. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R D U V W P Q T X Y S L G A B C I F E N n m i x y a b α β κ δ q u v f g h k r s d c : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w)
    (ultra : Maximal_d (ℳ := M) D U) (cc : FilterZF.Cc_d w D U)
    (chart : Rq_ordinal_quotient_d Z D κ U G δ q)
    (xs : Rq_words_d n P X) (af : Fn0_d D X α) (left : Ed_push_d (M := M) D X U α V)
    (ys : Rq_words_d m P Y) (bf : Fn0_d D Y β) (right : Ed_push_d (M := M) D Y U β W)
variable {θ H t l z j o J₀ p K₀ : M.Domain}
    (nw : M.mem n w) (mw : M.mem m w) (suc : M.SuccessorOf m n)
    (idx : Fseq_space_d J w w I)
variable {M₀ J₁ J₂ T₀ U₀ σ η : M.Domain}
variable (au : M.mem A U) (sf : Fn0_d n w s) (op : M.IsOrdinal P)
variable (ne : ∃ c, M.mem c δ)
    (plenty : ∀ i W, M.mem i w → GhPoolEntry (M := M) w P i W →
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r W L)
open UltimateL.Intro.WeakCollapse
variable (real : Baire_d J w R) (ad : AD_d J) (th : Theta J R θ)
    (pt : M.mem P θ) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q H)

set_predicate GhMeasureCover / ghMeasureCover_m (w R P) in M using J, Z.1 :=
  ⟪∃ L, Formula.satisfies_isFunction_iff(L) ∧ ∀ n ∈ w, ∀ V,
    GhPoolEntry(w,P,n,V) → ∃ r ∈ R, rd_entry0_sat_l(r,V,L)⟫

set_predicate GhGoodPool / ghGoodPool_m (w P Q H T E) in M using J, Z.1 :=
  ⟪GhCountedPool(w,E) ∧ ∀ x, Fn0_d(w,w,x) → tp_projection_sat_l(w,w,Q,H,T,x) →
    ∃ N, GhPoolTower(w,P,Q,T,E,x,N)⟫

include dc real ad th pt pair space in
set_option maxHeartbeats 2000000 in
theorem gh_wilson_pool (cover : GhMeasureCover Z w R P) (T : M.Domain) :
    ∃ E, GhGoodPool Z w P Q H T E := by
  obtain ⟨L,fg,onto⟩ := cover
  obtain ⟨I,idx⟩ := ZF.fseq_space_exists_l J Z real.1 w
  obtain ⟨D,U,_,_,_,ultra,cc,fine,A,au,counted⟩ := gh_martin_od Z real ad dc
  have plenty n V (nw : M.mem n w) (row : GhPoolEntry (M := M) w P n V) :
      ∃ B, M.mem B U ∧ ∀ S, M.mem S B → ∃ r, M.mem r S ∧ Rd_entry_d r V L := by
    obtain ⟨r,rr,rv⟩ := onto n nw V row
    obtain ⟨B,bu,hit⟩ := fine r rr
    exact ⟨B,bu,fun S sb => ⟨r,hit S sb,rv⟩⟩
  obtain ⟨B,e,bt,_,inj⟩ := gh_packed_letters Z pair real th pt
  obtain ⟨ν,_,bv,wv,vt,_⟩ := gh_reflecting_ranks Z real th bt B
  obtain ⟨κ,vk,kt,reg,weak⟩ := gh_cofinal_weak Z real ad th ν vt
  have ok := reg.isCardinal.1
  have wk := ok.transitive ν vk w wv
  have bk := ok.transitive ν vk B bv
  apply Classical.byContradiction
  intro no
  refine gh_bad_pools_impossible Z real.1 dc ultra cc idx (th.1.mem pt) plenty fg
    ⟨A,au,fun S sa => (counted S sa).2⟩ (T := T) (Q := Q) (θ := θ) ?_ ok wk
  intro E pool
  have fail : ∃ x, Fn0_d w w x ∧ Tp_projection_d J w w Q H T x ∧
      ¬ ∃ N, GhPoolTower (M := M) w P Q T E x N := by
    apply Classical.byContradiction
    intro all
    exact no ⟨E,pool,fun x xf hit => Classical.byContradiction fun bad => all ⟨x,xf,hit,bad⟩⟩
  obtain ⟨x,xf,hit,bad⟩ := fail
  obtain ⟨y,path⟩ := gh_play_branch Z pair space xf hit
  exact ⟨x,y,path,gh_ranks_for_pool Z dc pair space real ad th pt bt inj wk bk kt reg weak xf pool bad⟩

#print axioms gh_wilson_pool
end UltimateL.Intro.RankMarker
