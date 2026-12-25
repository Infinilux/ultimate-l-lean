import UltimateL_WoodinGHBoundedLayerMatrix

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


variable {c : M.Domain}

include Z in
set_option maxHeartbeats 1400000 in
/-- The objective uniqueness condition in the native carrier.
Every candidate satisfying the internal formula, not just the
selected tuple, is read in the ambient model. Its seed can vary. -/
theorem gh_layer_native_decoder
    (real : Baire_d J w R) (ad : AD_d J) (tr : M.TransitiveSet T) (rd : Rd_closed_d T)
    (wt : M.mem w T) (rt : M.mem R T) (xt : M.mem x T) (qt : M.mem q T)
    (jt : M.mem j T) (lt : M.mem L T) (pt : M.mem P T) (et : M.mem η T)
    (ht : M.mem H T) (st : M.mem S T) (at' : M.mem A T) (ft : M.mem F T) (ut : M.mem W T)
    (pair : GhPairCert J T η q c)
    (core : GhLayerCore (M:=M) w R x q j L P η H S A F W) (low : GhLayerLowDecode Z L w q x) :
    GhNativeRootDecoder (M:=M) T x ghLayerDecoder := by
  let ne : Nonempty {u // M.mem u T} := ⟨⟨x,xt⟩⟩
  let N := rt_model_l T ne
  let b : N.Domain := ⟨c,pair.2.2.1⟩
  let r : N.Domain := ⟨x,xt⟩
  have ord := (oc_pair_types_l J Z (gh_pair_cert_ambient Z pair)).2.2
  let ρ : Env N 1 := ⟨fun _ => b,fun _ => b⟩
  have ob : Formula.satisfies ρ (KP.ord0_m .newest) :=
    (rt_model_delta_l tr ne (KP.ord0_delta_l .newest) ρ).mpr
      ((KP.ord0_sat_l K (image_env_l (fun u : N.Domain => u.val) ρ) .newest).mpr ord)
  refine ⟨xt,(gh_raw_od_model_truth N r ghLayerDecoder gh_layer_decoder_closed).mpr ⟨b,ob,?_⟩⟩
  intro y
  rw [ghLayerDecoder,gh_layer_exists_read]
  constructor
  · rintro ⟨u,V,p,a,j',L',P',H',S',A',F',W',body⟩
    obtain ⟨uw,vr,pair',core',low'⟩ := (gh_layer_matrix_read Z real tr ne rd wt rt
      u V p a j' L' P' H' S' A' F' W' y b).mp body
    obtain ⟨ae,pq⟩ := oc_pair_injective_l J Z (gh_pair_cert_ambient Z pair') (gh_pair_cert_ambient Z pair)
    rw [uw,vr,ae,pq] at core'
    rw [uw,pq] at low'
    obtain ⟨wj,_,_,_,rl,ts,li,jl,index⟩ := gh_layer_core_extract Z core
    obtain ⟨wj',_,_,_,rl',ts',li',jl',index'⟩ := gh_layer_core_extract Z core'
    obtain ⟨τ,α,X,D,sw,st',fr⟩ := low
    obtain ⟨_,α',X',D',_,_,fr'⟩ := low'
    have yes := (gh_cut_frames Z (ja_transitive_l _ P₀ ts' jl'.2)
      (plain_jensen_limit_rud Z li' jl') real.1
      (ja_ordinal_subset_l P₀ ts' li'.1 jl'.2 w wj')).mpr ⟨α',X',D',fr'⟩
    have same := gh_layer_low_index_hits_agree Z real ad li wj ts jl rl li' wj' ts' jl' rl'
      index index' sw st' fr yes
    obtain rfl : y = r := Subtype.ext same
    exact fun _ => Iff.rfl
  · intro same
    obtain rfl := (rt_model_ext_l Z.1 tr ne).eq_of_same_members y r same
    let u : N.Domain := ⟨w,wt⟩
    let V : N.Domain := ⟨R,rt⟩
    let p : N.Domain := ⟨q,qt⟩
    let a : N.Domain := ⟨η,et⟩
    let j' : N.Domain := ⟨j,jt⟩
    let L' : N.Domain := ⟨L,lt⟩
    let P' : N.Domain := ⟨P,pt⟩
    let H' : N.Domain := ⟨H,ht⟩
    let S' : N.Domain := ⟨S,st⟩
    let A' : N.Domain := ⟨A,at'⟩
    let F' : N.Domain := ⟨F,ft⟩
    let W' : N.Domain := ⟨W,ut⟩
    exact ⟨u,V,p,a,j',L',P',H',S',A',F',W',
      (gh_layer_matrix_read Z real tr ne rd wt rt u V p a j' L' P' H' S' A' F' W' r b).mpr
        ⟨rfl,rfl,pair,core,low⟩⟩

include Z in
set_option maxHeartbeats 1500000 in
/-- A fixed alternative parameter-free decoder on a genuine native
Ready carrier *strictly below* the original Wadge cut. The formula is
not the original decoder on T. No Suslin or presentation claim. -/
theorem gh_layer_flexible_ready (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X D) (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ κ b T, M.IsCardinal J κ ∧ M.mem w κ ∧ M.IsOrdinalMultiplication J b κ w ∧
      M.mem b ζ ∧ Ja_d S b T ∧ M.mem T U ∧ (∃ s : M.mem S T, GhReadyAt (M:=M) S T s) ∧
      GhNativeRootDecoder (M:=M) T x ghLayerDecoder := by
  obtain ⟨κ,b,T,j,L,P,η,q',card,wk,_,ek,mul,bz,up,tu,⟨sT,ready⟩,wt,rt,xt,qt,jt,lt,pt,et,
    H,V,F,W,ht,vt,ft,ut,core,low⟩ := gh_layer_ready_compression Z real idx dc ad xr hard frame sw st
  have ts := hard.1.2.2.2.2.1.transitive
  have kb := gh_layer_first_block Z real.1 wk card.1 mul
  obtain ⟨c,_,pair⟩ := gh_layer_pair_inside Z ts up sT ready real.1 card wk kb ek
    (card.1.transitive η ek q' core.2.1)
  obtain ⟨li,_⟩ := gh_layer_product_limit Z real.1 wk card mul
  exact ⟨κ,b,T,card,wk,mul,bz,up,tu,⟨sT,ready⟩,gh_layer_native_decoder Z real ad
    (ja_transitive_l S P₀ ts up.2) (plain_jensen_limit_rud Z li up)
    wt rt xt qt jt lt pt et ht sT vt ft ut pair core low⟩

#print axioms gh_layer_native_decoder
#print axioms gh_layer_flexible_ready
end UltimateL.Intro.RankMarker
