import UltimateL_WoodinGHPlayPush

/-! A new common real digit on a large set, retaining enough
local witnesses to continue each individual play. -/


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

set_option maxHeartbeats 1400000 in
set_predicate GhLocalPlay / ghLocalPlay_m (w P Q T κ θ I L S n s V α q c x y) in M using Z, Z.1 :=
  ⟪∃ v a, rd_entry0_sat_l(S,v,α) ∧ GhPosition(w,P,Q,T,κ,θ,I,L,S,x,y,n,s,v,V,a) ∧
    GhCost(n,P,κ,V,α,q,a,c)⟫

set_predicate GhViable / ghViable_m (w P Q T κ θ I L S n s V α q h x y) in M using Z, Z.1 :=
  ⟪∃ c, rd_entry0_sat_l(S,c,h) ∧ GhLocalPlay(w,P,Q,T,κ,θ,I,L,S,n,s,V,α,q,c,x,y)⟫

variable (live : ∀ S, M.mem S A → ∃ x y,
    GhViable (M := M) w P Q T κ θ I L S n s V α q h x y)

include Z in
theorem gh_append_inside (suc : M.SuccessorOf m n) (uf : Fn0_d m P u)
    (tf : Fn0_d n P t) (tu : M.MemberSubset t u) (ui : Rd_entry_d n i u)
    (ty : M.MemberSubset t y) (yi : Rd_entry_d n i y) : M.MemberSubset u y := by
  intro d du
  obtain ⟨j,a,ja⟩ := (fn0_function_l K uf).1.1 d du
  have e : Rd_entry_d j a y := by
    have ju : Rd_entry_d j a u := ⟨d,ja,du⟩
    rcases (suc j).mp (uf.bound_l ju).1 with jn|eq
    · obtain ⟨k,_,b,jk,bt⟩ := tf.2.1 j jn
      obtain rfl := (fn0_function_l K uf).1.2 j k a ⟨b,jk,tu b bt⟩ ju
      exact ⟨b,jk,ty b bt⟩
    · obtain rfl := Z.1.eq_of_same_members j n eq
      exact (fn0_function_l K uf).1.2 _ _ _ ui ju ▸ yi
  obtain ⟨b,jb,by'⟩ := e
  exact J.unique jb ja ▸ by'

include Z hw ultra cc nw suc au sf live in
set_option maxHeartbeats 1200000 in
theorem gh_play_real :
    ∃ t B, Fn0_d m w t ∧ M.mem B U ∧ ∀ S, M.mem S B →
      ∃ x y, GhViable (M := M) w P Q T κ θ I L S n s V α q h x y ∧ M.MemberSubset t x := by
  obtainₛ C,un := ⟪A ∪ w⟫
  obtainₛ F,_rel,read := ⟪S,i ∈ C | ∃ x y, GhViable(w,P,Q,T,κ,θ,I,L,S,n,s,V,α,q,h,x,y) ∧
    rd_entry0_sat_l(n,i,x)⟫ using J
  have total S (sa : M.mem S A) : ∃ i, M.mem i w ∧ Rd_entry_d S i F := by
    obtain ⟨x,y,yes⟩ := live S sa
    have xf : Fn0_d w w x := by
      obtain ⟨_,_,_,_,_,pos,_⟩ := yes
      exact pos.1.1
    obtain ⟨i,iw,ni⟩ := xf.2.1 n nw
    exact ⟨i,iw,(read S i).mpr ⟨(un S).mpr (.inl sa),(un i).mpr (.inr iw),x,y,yes,ni⟩⟩
  obtain ⟨i,iw,B,bu,hit⟩ := gh_stable_digit Z ultra cc au total
  obtain ⟨t,tf,st,ti⟩ := gh_play_append Z ((hw.isOrdinal K).mem nw) suc sf iw
  refine ⟨t,B,tf,bu,?_⟩
  intro S sb
  obtain ⟨_,_,x,y,yes,xi⟩ := (read S i).mp (hit S sb)
  refine ⟨x,y,yes,?_⟩
  obtain ⟨_,_,_,_,_,pos,_⟩ := yes
  exact gh_append_inside Z suc tf sf st ti pos.2.1 xi

#print axioms gh_append_inside
#print axioms gh_play_real
end UltimateL.Intro.RankMarker
