import UltimateL_WoodinGHPlayWord

/-! The second coordinate of the game is an ordinal-valued
function on the fixed sample space. Viability only asserts that
the other data admit local witnesses on a large set. -/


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

set_option maxHeartbeats 1900000 in
set_predicate GhRound / ghRound_m (w D U P Q T κ θ I L q h) in M using Z, Z.1 :=
  ⟪∃ n ∈ w, ∃ s X α V, Fn0_d(n,w,s) ∧ Rq_words_d(n,P,X) ∧ Fn0_d(D,X,α) ∧
    Ed_push_d(D,X,U,α,V) ∧ ∃ A ∈ U, ∀ S ∈ A, ∃ x y, GhViable(w,P,Q,T,κ,θ,I,L,S,n,s,V,α,q,h,x,y)⟫

include Z chart ne in
set_option maxHeartbeats 1400000 in
theorem gh_local_choice (sub : M.MemberSubset A D) (total : ∀ S, M.mem S A → ∃ c, M.mem c δ ∧
      (∀ d, Rd_entry_d S d h → M.mem c d) ∧
      ∃ x y, GhLocalPlay (M := M) w P Q T κ θ I L S n s V α q c x y) :
    ∃ k, Fn0_d D δ k ∧ ∀ S, M.mem S A → (∃ x y,
      GhViable (M := M) w P Q T κ θ I L S n s V α q k x y) ∧
      ∀ c d, Rd_entry_d S c k → Rd_entry_d S d h → M.mem c d := by
  obtainₛ C,un := ⟪A ∪ δ⟫
  obtainₛ F,_rel,read := ⟪S,c ∈ C | (∀ d, rd_entry0_sat_l(S,d,h) → c ∈ d) ∧
    ∃ x y, GhLocalPlay(w,P,Q,T,κ,θ,I,L,S,n,s,V,α,q,c,x,y)⟫ using J
  obtain ⟨k,kf,pick⟩ := gh_play_choice Z chart.ordinal ne D (A := A) (F := F) (by
    intro S sa
    obtain ⟨c,cd,p⟩ := total S sa
    exact ⟨c,cd,(read S c).mpr ⟨(un S).mpr (.inl sa),(un c).mpr (.inr cd),p⟩⟩)
  refine ⟨k,kf,?_⟩
  intro S sa
  constructor
  · obtain ⟨c,_,sc⟩ := kf.2.1 S (sub S sa)
    obtain ⟨_,_,_,x,y,p⟩ := (read S c).mp (pick S sa c sc)
    exact ⟨x,y,c,sc,p⟩
  · exact fun c d sc => ((read S c).mp (pick S sa c sc)).2.2.1 d

include Z hw ultra chart xs af ys bf right nw mw suc ne in
set_option maxHeartbeats 1500000 in
theorem gh_local_next (along : GhExtending (M := M) U α β)
    (proj : Rq_project_at_d P n m V W) (row : GhPoolEntry (M := M) w P m W)
    (tf : Fn0_d m w t) (active : GhActive (M := M) m P Q T t W)
    (code : ∃ r, M.mem r S ∧ Rd_entry_d r W L)
    (choice : GhViable (M := M) w P Q T κ θ I L S n s V α q h x y)
    (hf : Fn0_d D δ h) (tx : M.MemberSubset t x) (su : Rd_entry_d S u β)
    (uy : M.MemberSubset u y) :
    ∃ c, M.mem c δ ∧ (∀ d, Rd_entry_d S d h → M.mem c d) ∧
      ∃ x y, GhLocalPlay (M := M) w P Q T κ θ I L S m t W β q c x y := by
  obtain ⟨d,sd,v,a,_,pos,cost⟩ := choice
  obtain ⟨b,good,drop⟩ := gh_position_next Z hw nw mw suc pos row code proj tf tx uy active
  obtain ⟨c,cd,next⟩ := gh_cost_exists Z chart ys bf right ne b
  refine ⟨c,cd,?_,x,y,u,b,su,good,next⟩
  intro k sk
  obtain rfl := (fn0_function_l K hf).1.2 _ _ _ sd sk
  exact gh_cost_drop Z ultra chart xs af ys right along cost next drop

#print axioms gh_local_choice
#print axioms gh_local_next
end UltimateL.Intro.RankMarker
