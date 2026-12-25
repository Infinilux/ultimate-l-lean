import UltimateL_WoodinGHSlidingHartogs
import UltimateL_WoodinGHBoundedLayerInside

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


include Z in
theorem gh_layer_larger_initial (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (jz : M.mem j ζ) (ez : M.mem η ζ) :
    ∃ κ, M.IsCardinal J κ ∧ M.mem w κ ∧ M.mem j κ ∧ M.mem η κ ∧ M.mem κ ζ := by
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  obtain ⟨card,larger⟩ := gh_sliding_hard_limit Z real ad dc idx xr hard
  obtain ⟨ν,nz,inf,jn,en⟩ := ZF.common_cardinal_l J Z card.1 wz jz ez
  obtain ⟨κ,hart⟩ := ZF.exists_hartogsNumber Z J ν
  exact ⟨κ,hart.isCardinal Z J,(hart.2 w (real.1.isOrdinal K)).mpr inf.2,
    (hart.2 j (card.1.mem jz)).mpr jn,(hart.2 η (card.1.mem ez)).mpr en,
    larger ν inf nz κ hart⟩

include Z in
set_option maxHeartbeats 1400000 in
/-- All certificates can be *reconstructed* in any higher native Ready
level of the same seed above the two ordinals. This does not require
that the Mostowski collapse or its image is carried by the new level. -/
theorem gh_layer_realize_body (real : Baire_d J w R)
    (seed : Seed (M:=M) A R S) (lev : Ja_d S b T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (jb : M.mem j b) (eb : M.mem η b) (qe : M.mem q η) (wj : M.mem w j)
    (li : M.IsLimitOrdinal j) (jl : Ja_d S j L) (rl : M.mem R L)
    (check : GhLayerIndex (M:=M) w R L P η H) (low : GhLayerLowDecode Z L w q x) :
    M.mem w T ∧ M.mem R T ∧ M.mem x T ∧ M.mem q T ∧ M.mem j T ∧ M.mem L T ∧ M.mem P T ∧ M.mem η T ∧
    ∃ G V F W, M.mem G T ∧ M.mem V T ∧ M.mem F T ∧ M.mem W T ∧
      GhLayerCore (M:=M) w R x q j L P η G S V F W ∧ GhLayerLowDecode Z L w q x := by
  have tr := seed.transitive
  have tt := ja_transitive_l S P₀ tr lev.2
  have sub := ja_ordinal_subset_l P₀ tr lev.1 lev.2
  have lt := ja_mem_l S P₀ jb jl.2 lev.2
  have rt := tt L lt R rl
  obtain ⟨pt,G,gt,_,idx⟩ := gh_layer_index_inside Z real tr lev st ready rt lt eb check
  obtain ⟨W,V,F,wt,vt,ft,cert,jv,entry⟩ :=
    gh_local_native_jensen_certificate Z tt st ready (sub j jb) li.1 jl
  have copy := low
  obtain ⟨_,a',X',D',_,_,fr⟩ := copy
  obtain ⟨ql,xl,_⟩ := (gh_cut_frames Z (ja_transitive_l S P₀ tr jl.2)
    (plain_jensen_limit_rud Z li jl) real.1 (ja_ordinal_subset_l P₀ tr li.1 jl.2 w wj)).mpr ⟨a',X',D',fr⟩
  exact ⟨sub w (lev.1.transitive j jb w wj),rt,tt L lt x xl,tt L lt q ql,sub j jb,lt,pt,sub η eb,
    G,V,F,W,gt,vt,ft,wt,⟨wj,qe,ql,xl,rl,tr,li.1,li.2.2,cert,jv,entry,idx⟩,low⟩

include Z in
set_option maxHeartbeats 2200000 in
/-- A strictly smaller complete Ready carrier *and* a below-cut
decoding level whose entire bounded matrix is present in that carrier.
The original decoder is used on L, not on T. -/
theorem gh_layer_ready_compression (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X D) (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ κ b T j L P η q', M.IsCardinal J κ ∧ M.mem w κ ∧ M.mem j κ ∧ M.mem η κ ∧
      M.IsOrdinalMultiplication J b κ w ∧ M.mem b ζ ∧ Ja_d S b T ∧ M.mem T U ∧
      (∃ st : M.mem S T, GhReadyAt (M:=M) S T st) ∧
      M.mem w T ∧ M.mem R T ∧ M.mem x T ∧ M.mem q' T ∧ M.mem j T ∧ M.mem L T ∧ M.mem P T ∧ M.mem η T ∧
      ∃ G V F W, M.mem G T ∧ M.mem V T ∧ M.mem F T ∧ M.mem W T ∧
        GhLayerCore (M:=M) w R x q' j L P η G S V F W ∧ GhLayerLowDecode Z L w q' x := by
  obtain ⟨j,L,P,η,H,q',jz,ez,qe,wj,li,jl,rl,check,low,_⟩ :=
    gh_layer_strict_compression Z real idx dc ad xr hard frame sw st
  obtain ⟨κ,card,wk,jk,ek,kz⟩ := gh_layer_larger_initial Z real idx dc ad xr hard jz ez
  have wz := gh_sliding_hard_uncountable Z real idx xr hard
  have cardz := gh_sliding_hard_cardinal Z real ad idx xr hard
  obtain ⟨b,bm,_⟩ := ZF.ordinalMultiplication_existsUnique Z J κ (real.1.isOrdinal K)
  have bz := gh_layer_product_small Z real.1 wz cardz kz wz bm
  have kb := gh_layer_first_block Z real.1 wk card.1 bm
  obtain ⟨T,jt⟩ := ja_value_exists_l S P₀ b
  have up : Ja_d S b T := ⟨cardz.1.mem bz,jt⟩
  obtain ⟨⟨_,_,_,ar,seed,lev,_⟩,zb,_⟩ := hard
  obtain ⟨sT,ready⟩ := gh_layer_ready_at_initial_omega Z real.1 wk card bm real ar seed up
  exact ⟨κ,b,T,j,L,P,η,q',card,wk,jk,ek,bm,bz,up,ja_mem_l S P₀ (lev.1.transitive ζ zb b bz) jt lev.2,
    ⟨sT,ready⟩,gh_layer_realize_body Z real seed up sT ready (up.1.transitive κ kb j jk)
      (up.1.transitive κ kb η ek) qe wj li jl rl check low⟩

#print axioms gh_layer_larger_initial
#print axioms gh_layer_realize_body
#print axioms gh_layer_ready_compression
end UltimateL.Intro.RankMarker
