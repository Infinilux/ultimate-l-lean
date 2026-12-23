import UltimateL_WoodinGHPlayReal

/-! Choose the next ordinal digit by a minimum over all viable
witnesses for the new real prefix. -/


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

variable (ready : ∀ S, M.mem S A → ∃ x y,
    GhViable (M := M) w P Q T κ θ I L S n s V α q h x y ∧ M.MemberSubset t x)

include Z hw ultra xs af ys nw suc au op ready in
set_option maxHeartbeats 1600000 in
theorem gh_play_word :
    ∃ β, Fn0_d D Y β ∧ GhExtending (M := M) U α β ∧ ∀ S, M.mem S A → ∀ u, Rd_entry_d S u β →
      ∃ x y, GhViable (M := M) w P Q T κ θ I L S n s V α q h x y ∧
        M.MemberSubset t x ∧ M.MemberSubset u y := by
  obtainₛ C,un := ⟪A ∪ P⟫
  obtainₛ F,_rel,read := ⟪S,i ∈ C | ∃ x y, GhViable(w,P,Q,T,κ,θ,I,L,S,n,s,V,α,q,h,x,y) ∧
    t ⊆ x ∧ rd_entry0_sat_l(n,i,y)⟫ using J
  have total S (sa : M.mem S A) : ∃ i, M.mem i P ∧ Rd_entry_d S i F := by
    obtain ⟨x,y,yes,tx⟩ := ready S sa
    have branch : GhPlayBranch (M := M) w P Q T x y := by
      obtain ⟨_,_,_,_,_,pos,_⟩ := yes
      exact pos.1
    obtain ⟨i,ip,ni⟩ := branch.2.1.2.1 n nw
    exact ⟨i,ip,(read S i).mpr ⟨(un S).mpr (.inl sa),(un i).mpr (.inr ip),x,y,yes,tx,ni⟩⟩
  obtain ⟨S,sa⟩ := ultra.2.1 A au
  obtain ⟨i,ip,_⟩ := total S sa
  obtain ⟨f,ff,pick⟩ := gh_play_choice Z op ⟨i,ip⟩ D total
  obtain ⟨β,bf,step⟩ := gh_append_family Z hw xs af ys nw suc ff
  refine ⟨β,bf,⟨A,au,?_⟩,?_⟩
  · intro R ra v u rv ru
    obtain ⟨k,_,rk⟩ := ff.2.1 R (ultra.1.1 A au R ra)
    obtain ⟨z,rz,vz,_⟩ := step R v k rv rk
    exact (fn0_function_l K bf).1.2 _ _ _ rz ru ▸ vz
  · intro R ra u ru
    obtain ⟨k,_,rk⟩ := ff.2.1 R (ultra.1.1 A au R ra)
    obtain ⟨_,_,x,y,yes,tx,yk⟩ := (read R k).mp (pick R ra k rk)
    refine ⟨x,y,yes,tx,?_⟩
    obtain ⟨_,_,v,_,rv,pos,_⟩ := yes
    obtain ⟨z,rz,vz,zk⟩ := step R v k rv rk
    obtain rfl := (fn0_function_l K bf).1.2 _ _ _ ru rz
    exact gh_append_inside Z suc ((ys u).mp (bf.bound_l ru).2)
      ((xs v).mp (af.bound_l rv).2) vz zk pos.2.2.1 yk

#print axioms gh_play_word
end UltimateL.Intro.RankMarker
