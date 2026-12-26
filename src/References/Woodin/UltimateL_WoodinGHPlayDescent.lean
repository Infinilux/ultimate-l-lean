import UltimateL_WoodinGHPlayRound

/-! Fineness brings the new pushforward measure into almost
every pool. Reapply each local ranking to this move, and compare
both ranks in the same quotient. -/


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

include Z hw ultra cc chart op ne plenty in
set_option maxHeartbeats 2400000 in
theorem gh_round_step (hf : Fn0_d D δ h)
    (round : GhRound (M := M) w D U P Q T κ θ I L q h) :
    ∃ k, Fn0_d D δ k ∧ GhRound (M := M) w D U P Q T κ θ I L q k ∧
      ∃ E, M.mem E U ∧ ∀ S, M.mem S E → Rq_point_d δ k h S := by
  obtain ⟨n,nw,s,X,α,V,sf,xs,af,left,A,au,live⟩ := round
  obtain ⟨m,suc,mw⟩ := hw.1.2 n nw
  obtain ⟨Y,space⟩ := ZF.exists_functionSpace Z J m P
  have ys := (rq_words_l Z).mpr space
  obtain ⟨t,B,tf,bu,ready⟩ := gh_play_real Z hw ultra cc nw suc au sf live
  obtain ⟨β,bf,along,move⟩ := gh_play_word Z hw ultra xs af ys nw suc bu op ready
  obtain ⟨W,right,uw⟩ := ed_push_measure_l Z ultra bf
  have row : GhPoolEntry (M := M) w P m W := ⟨Y,ys,uw,gh_push_cc Z right bf cc⟩
  have proj := gh_play_projects Z ultra xs af left ys bf right (fun i hi => (suc i).mpr (.inl hi)) along
  have active : GhActive (M := M) m P Q T t W := by
    apply gh_play_active Z ultra ys bf right bu
    intro S sb u su
    obtain ⟨x,y,⟨_,_,_,_,_,pos,_⟩,tx,uy⟩ := move S sb u su
    exact pos.1.2.2 m mw t u tf tx ((ys u).mp (bf.bound_l su).2) uy
  obtain ⟨C,cu,codes⟩ := plenty m W mw row
  obtain ⟨E,eu,eb,ec⟩ := ultra.1.2.2.2 B C bu cu
  have sub := ultra.1.1 E eu
  obtain ⟨k,kf,pick⟩ := gh_local_choice Z chart ne sub (h := h) (n := m) (s := t) (V := W)
    (α := β) (w := w) (P := P) (Q := Q) (T := T) (θ := θ) (I := I) (L := L) (by
      intro S se
      obtain ⟨u,_,su⟩ := bf.2.1 S (sub S se)
      obtain ⟨x,y,choice,tx,uy⟩ := move S (eb S se) u su
      exact gh_local_next Z hw ultra chart xs af ys bf right nw mw suc ne along proj row tf active
        (codes S (ec S se)) choice hf tx su uy)
  refine ⟨k,kf,⟨m,mw,t,Y,β,W,tf,ys,bf,right,E,eu,fun S se => (pick S se).1⟩,E,eu,?_⟩
  intro S se
  obtain ⟨c,cd,sc⟩ := kf.2.1 S (sub S se)
  obtain ⟨d,dd,sd⟩ := hf.2.1 S (sub S se)
  exact ⟨c,cd,d,dd,sc,sd,(pick S se).2 c d sc sd⟩

include Z hw dc ultra cc chart op ne plenty in
set_option maxHeartbeats 1800000 in
theorem gh_no_round (hf : Fn0_d D δ h)
    (round : GhRound (M := M) w D U P Q T κ θ I L q h) : False := by
  obtain ⟨G',δ',q',ch⟩ := rq_ordinal_quotient_l Z hw dc chart.ordinal ne ultra cc
  obtainₛ B,read := ⟪i ∈ δ' | ∃ f, rd_entry0_sat_l(f,i,q') ∧
    GhRound(w,D,U,P,Q,T,κ,θ,I,L,q,f)⟫
  obtain ⟨a,ad,ha⟩ := ch.function.2.2 h ((ch.space h).mpr (fn0_function_l K hf))
  obtain ⟨b,bb,least⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨ad,h,ha,round⟩⟩
  obtain ⟨_,f,fb,play⟩ := (read b).mp bb
  have ff := fn0_of_function_l K ((ch.space f).mp (ch.function.input_mem_of_pairMember fb))
  obtain ⟨k,kf,next,below⟩ := gh_round_step Z hw ultra cc chart op ne plenty ff play
  obtain ⟨c,cd,kc⟩ := ch.function.2.2 k ((ch.space k).mpr (fn0_function_l K kf))
  exact least c ((read c).mpr ⟨cd,k,kc,next⟩) ((ch.read k f c b kc fb).2.mpr below)

#print axioms gh_round_step
#print axioms gh_no_round
end UltimateL.Intro.RankMarker
