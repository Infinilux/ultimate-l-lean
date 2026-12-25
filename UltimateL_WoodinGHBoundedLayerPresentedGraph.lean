import UltimateL_WoodinGHBoundedLayerPresent

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open InnerModel.Relative

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

local_alias "P₀" => ZF.models_kpi_l Z
variable {S T B C U X Y β b i j s t h k : M.Domain}
variable {D E L A H Q R V w a d e z κ m n : M.Domain}

variable {I f g x q α ζ τ η F W u v y p : M.Domain}

variable {o P G P₁ G₁ U₁ X₁ D₁ S₁ β₁ T₁ : M.Domain}

variable {ν ρ θ δ γ : M.Domain}

variable (real : Baire_d J w R) (idx : Kc_index_d J w f g) (ad : AD_d J)
  (dc : Dc_d J w) (th : Theta J R θ)
  (un : GhSCSUniverse Z w R f g U) (height : GhUnionHeight (M:=M) U δ)
  (card : M.IsCardinal J δ)
  (lim : M.IsLimitOrdinal j) (wj : M.mem w j)
  (tr : M.TransitiveSet S) (lev : Ja_d S j L) (rl : M.mem R L)
  (check : GhLayerIndex (M:=M) w R L P η H) (rw : RankedWadge (D:=M) w R Q ν W)

include Z real idx ad dc th un height card lim wj lev rl check rw in
set_option maxHeartbeats 2500000 in
/-- A new marked graph on the full literal carrier, with two true
trees and the required trace of the one fixed alternative decoder. -/
theorem gh_layer_present_graph_at_card
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) (xr : M.mem x R)
    (qe : M.mem q η) (low : GhLayerLowDecode Z L w q x)
    (ck : M.IsCardinal J κ) (jk : M.mem j κ) (ek : M.mem η κ)
    (kd : M.mem κ δ) (cf : M.IsCofinality J γ δ) (kg : M.mem κ γ) :
    ∃ b T B, M.IsOrdinalMultiplication J b κ w ∧ M.mem b δ ∧ Ja_d S b T ∧
      GhNativeCarrier Z w R θ f g T ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      GhNativeRootDecoder (M:=M) T x ghLayerDecoder ∧
      M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ GhTwoSuslin Z w R B ∧
      GhNativeDecoderData (M:=M) w R f g x B ghLayerDecoder ∧
      Rt_truth_d B R (ghTraceReal ghLayerDecoder gh_layer_decoder_closed) (fun i => [x,f,g].get i) := by
  have wk := ck.1.transitive _ jk _ wj
  have wd := card.1.transitive _ kd _ wk
  have wg := cf.1.1.transitive _ kg _ wk
  obtain ⟨b,bm,_⟩ := ZF.ordinalMultiplication_existsUnique Z J κ (real.1.isOrdinal K)
  have bd := gh_layer_product_small Z real.1 wd card kd wd bm
  have bg := gh_layer_product_small Z real.1 wg cf.1 kg wg bm
  have kb := gh_layer_first_block Z real.1 wk ck.1 bm
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
  have up : Ja_d S b T := ⟨card.1.mem bd,jt⟩
  have eb := up.1.transitive _ kb _ ek
  obtain ⟨st,ready⟩ := gh_layer_ready_at_initial_omega Z real.1 wk ck bm real ar seed up
  have native := gh_layer_present_stage Z real idx ad dc th un height card lim wj lev rl check rw
    seed ar up eb bd cf bg
  obtain ⟨wt,rt,xt,qt,jt',lt,pt,et,G,V,F,W,gt,vt,ft,ut,core,low'⟩ :=
    gh_layer_realize_body Z real seed up st ready (up.1.transitive _ kb _ jk) eb qe wj lim lev rl check low
  obtain ⟨c,_,pair⟩ := gh_layer_pair_inside Z seed.transitive up st ready real.1 ck wk kb ek
    (ck.1.transitive η ek q qe)
  obtain ⟨li,_⟩ := gh_layer_product_limit Z real.1 wk ck bm
  have root := gh_layer_native_decoder Z real ad (ja_transitive_l S P₀ seed.transitive up.2)
    (plain_jensen_limit_rud Z li up) wt rt xt qt jt' lt pt et gt st vt ft ut pair core low'
  obtain ⟨B,D,M₁,pb,wc,read,edge,mark⟩ := native
  have both := gh_two_suslin_of_presented Z real ad dc th pb
  have data : GhNativeDecoderData (M:=M) w R f g x B ghLayerDecoder :=
    ⟨D,T,M₁,A,S,wc,read,edge,mark,ar,seed,⟨st,ready⟩,root⟩
  exact ⟨b,T,B,bm,bd,up,⟨B,D,M₁,pb,wc,read,edge,mark⟩,⟨st,ready⟩,root,
    both.1,pb,both,data,gh_trace_of_native_decoder_data Z real dc idx xr both.1
      ghLayerDecoder gh_layer_decoder_closed data⟩

include Z real idx ad dc th un height card lim wj lev rl check rw in
set_option maxHeartbeats 1550000 in
/-- At a regular height the *only size bound* used on the certificate
is that its true index and its true Wadge length are below δ. -/
theorem gh_layer_present_graph
    (seed : Seed (M:=M) A R S) (ar : M.MemberSubset A R) (xr : M.mem x R)
    (qe : M.mem q η) (low : GhLayerLowDecode Z L w q x)
    (cf : M.IsCofinality J δ δ) (jd : M.mem j δ) (ed : M.mem η δ) :
    ∃ B, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ GhTwoSuslin Z w R B ∧
      GhNativeDecoderData (M:=M) w R f g x B ghLayerDecoder ∧
      Rt_truth_d B R (ghTraceReal ghLayerDecoder gh_layer_decoder_closed) (fun i => [x,f,g].get i) := by
  have larger := (gh_union_limit_cardinal Z real idx ad dc th un height card).2
  obtain ⟨κ,kd,ck,jk,ek⟩ : ∃ κ, M.mem κ δ ∧ M.IsCardinal J κ ∧ M.mem j κ ∧ M.mem η κ := by
    rcases KP.ordinal_trichotomy_l K lim.1 (card.1.mem ed) with eq|lt|gt
    · obtain ⟨k,kd,kc,jk⟩ := larger _ jd
      exact ⟨k,kd,kc,jk,eq ▸ jk⟩
    · obtain ⟨k,kd,kc,ek⟩ := larger _ ed
      exact ⟨k,kd,kc,kc.1.transitive _ ek _ lt,ek⟩
    · obtain ⟨k,kd,kc,jk⟩ := larger _ jd
      exact ⟨k,kd,kc,jk,kc.1.transitive _ jk _ gt⟩
  obtain ⟨_,_,B,_,_,_,_,_,_,result⟩ := gh_layer_present_graph_at_card Z real idx ad dc th un height
    card lim wj lev rl check rw seed ar xr qe low ck jk ek kd cf kd
  exact ⟨B,result⟩

#print axioms gh_layer_present_graph_at_card
#print axioms gh_layer_present_graph
end UltimateL.Intro.RankMarker
