import UltimateL_WoodinGHPlaySample

/-! Almost every sample contains one valid row for every
dimension. No single sequence of defaults is required in advance. -/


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

include Z ultra cc in
theorem gh_push_row (xs : Rq_words_d n P X) (af : Fn0_d D X α) :
    ∃ V, Ed_push_d (M := M) D X U α V ∧ GhPoolEntry (M := M) w P n V := by
  obtain ⟨V,push,uv⟩ := ed_push_measure_l Z ultra af
  exact ⟨V,push,X,xs,uv,gh_push_cc Z push af cc⟩

include Z hw dc ultra cc plenty in
theorem gh_plenty_base (pne : ∃ i, M.mem i P) :
    ∃ A, M.mem A U ∧ ∀ S, M.mem S A → ∀ n, M.mem n w →
      ∃ V, GhPoolEntry (M := M) w P n V ∧ ∃ r, M.mem r S ∧ Rd_entry_d r V L := by
  obtain ⟨i,ip⟩ := pne
  obtainₛ C,un := ⟪w ∪ U⟫
  obtainₛ F,_rel,read := ⟪n,B ∈ C | ∀ S ∈ B, ∃ V, GhPoolEntry(w,P,n,V) ∧
    ∃ r ∈ S, rd_entry0_sat_l(r,V,L)⟫ using J
  have total n (nw : M.mem n w) : ∃ B, M.mem B U ∧ Rd_entry_d n B F := by
    obtain ⟨X,words⟩ := ZF.exists_functionSpace Z J n P
    have xs := (rq_words_l Z).mpr words
    obtain ⟨v,vf,_⟩ := fn0_constant_l K (A := n) ip
    obtain ⟨α,af,_⟩ := fn0_constant_l K (A := D) ((xs v).mpr vf)
    obtain ⟨V,_,row⟩ := gh_push_row Z ultra cc xs af
    obtain ⟨B,bu,hit⟩ := plenty n V nw row
    exact ⟨B,bu,(read n B).mpr ⟨(un n).mpr (.inl nw),(un B).mpr (.inr bu),
      fun S sb => ⟨V,row,hit S sb⟩⟩⟩
  obtain ⟨f,ff,pick⟩ := dc_uniformize_l Z hw dc total
  obtain ⟨A,au,meet⟩ := gh_countable_meet Z ultra cc ff
  refine ⟨A,au,?_⟩
  intro S sa n nw
  obtain ⟨B,_,nb⟩ := ff.2.1 n nw
  exact ((read n B).mp (pick n B nb)).2.2 S (meet S sa n B nb)

include Z in
theorem gh_play_branch (pair : M.IsCartesianProduct J Q w P) (space : Fseq_space_d J w Q H)
    (xf : Fn0_d w w x) (hit : Tp_projection_d J w w Q H T x) :
    ∃ y, GhPlayBranch (M := M) w P Q T x y := by
  obtain ⟨y,q,yf,qf,zip,branch⟩ := (tp_zip_branch_l Z pair xf).mp hit
  refine ⟨y,xf,yf,?_⟩
  intro n nw s v sf sx vf vy
  obtain ⟨r,rf,z⟩ := td_zip_exists_l Z pair sf vf
  have sub := (Td_zip_d.subset_l Z sf vf rf z zip).mpr ⟨sx,vy⟩
  exact ⟨r,branch r ((space r).mpr ⟨n,nw,fn0_function_l K rf⟩) sub,rf,z⟩

#print axioms gh_push_row
#print axioms gh_plenty_base
#print axioms gh_play_branch
end UltimateL.Intro.RankMarker
