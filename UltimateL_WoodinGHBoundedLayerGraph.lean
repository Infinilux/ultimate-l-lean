import UltimateL_WoodinGHBoundedLayerDispatch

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
set_option maxHeartbeats 1400000 in
/-- A short Jensen level, not just a hull of that level, has an actual
real surjection belonging to the larger carrier. The upper bound is
the Wadge length of the real part, not its Jensen height. -/
theorem gh_layer_hard_surjection
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (bz : M.mem b ζ) (jt : Ja_d S b T) (st : M.mem S T) (wb : M.mem w b) :
    ∃ D, M.mem D U ∧ M.IsSetFunctionFromTo J D R T ∧ M.IsSetSurjectiveOnto J D R T := by
  obtain ⟨η,be,oe,F,W,fn,onto,wu,cmp⟩ := (gh_sliding_hard_lengths Z real idx xr hard).2 b bz
  obtain ⟨⟨_,_,_,ar,seed,lev,⟨su,ready⟩,_⟩,zb,_⟩ := hard
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z lev tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have ru := tu S su R rs
  have bb := lev.1.transitive ζ zb b bz
  have bu := ((ht b).mp bb).1
  have cu := ja_mem_l S P₀ bb jt.2 lev.2
  have sub := oe.transitive b be
  obtain ⟨G,gu,read⟩ := gh_ordinal_prefix_inside Z oe fn onto cmp tr lim lev ht cross rs wu bb sub
  obtain ⟨D,du,df,do'⟩ := gh_local_seed_surj Z real idx lim lev su ar seed
  obtain ⟨P,_,H,pu,space,_,_,_,hu,covers,unique,_⟩ :=
    gh_local_named_jensen Z real idx lim tr lev su ready ru cu bu ⟨w,wb⟩ jt du df do'
  have tab : GhFiniteTable Z R b T U w :=
    ⟨P,H,pu,space,hu,covers,fun a p r y z apr ay az =>
      unique p r y z ⟨a,apr,ay⟩ ⟨a,apr,az⟩⟩
  exact gh_layer_table_surjection Z real idx fn onto tr lim lev ru bu cu st tab gu read sub

include Z in
set_option maxHeartbeats 2000000 in
/-- The completed marked graph of the *specified* lower carrier is
itself an element of U. The formula does not change during the
passage from a native decoder to its real encoding. -/
theorem gh_layer_hard_graph
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (bz : M.mem b ζ) (jt : Ja_d S b T) (st : M.mem S T) (ready : GhReadyAt (M:=M) S T st)
    (φ : Formula 1 2) (cl : φ.FreeClosed) (root : GhNativeRootDecoder (M:=M) T x φ) :
    ∃ B, M.mem B U ∧ M.MemberSubset B R ∧ WadgeStrict (D:=M) w R B E ∧
      GhNativeDecoderData (M:=M) w R f g x B φ ∧
      Rt_truth_d B R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  have copy := hard
  obtain ⟨⟨er,_,_,ar,seed,lev,⟨su,good⟩,_,_,_,out,_⟩,zb,_⟩ := copy
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr lev.2
  have tt := ja_transitive_l S P₀ tr jt.2
  obtain ⟨lim,_⟩ := gh_native_jensen_ready_height Z lev tu su good
  have wb := gh_native_ready_above_omega Z real seed jt tt st ready
  have wβ := gh_native_ready_above_omega Z real seed lev tu su good
  have rs : M.mem R S := by
    obtain ⟨p,pr,_,ps,_⟩ := seed
    exact tr p ps R ((pr R).mpr (.inr rfl))
  have ru := tu S su R rs
  have tU := ja_mem_l S P₀ (lev.1.transitive ζ zb b bz) jt.2 lev.2
  obtain ⟨D,du,df,donto⟩ := gh_layer_hard_surjection Z real idx xr hard bz jt st wb
  obtain ⟨G,gu,gf,go,literal⟩ := gh_local_marked_surjection Z real idx lim tr lev ru tU du
    (tt R (tt S st R rs)) df donto
  obtain ⟨B,P,bu,br,read,edge⟩ := gh_local_forward_code Z real idx lim tr lev ru tU gu gf
  have wc : Wc_map_d R P T G := by
    refine ⟨tt,fn0_of_function_l K gf,go,?_⟩
    intro a _ y _ ay u ut
    constructor
    · intro uy
      obtain ⟨v,vr,vu⟩ := go u ut
      exact ⟨v,vr,(edge v a u y vu ay).mpr uy,vu⟩
    · rintro ⟨v,_,va,vu⟩
      exact (edge v a u y vu ay).mp va
  have data : GhNativeDecoderData (M:=M) w R f g x B φ :=
    ⟨P,T,G,A,S,wc,read,edge,literal,ar,seed,⟨st,ready⟩,root⟩
  exact ⟨B,bu,br,gh_layer_separates Z real ad lim wβ tr lev ru br bu er out,data,
    gh_trace_of_native_decoder_data Z real dc idx xr br φ cl data⟩

include Z in
/-- Actual strict drop for the single fixed *alternative* decoder.
This does not assert that B passes the old decoder or has a positive
tree. It never invokes old minimality with the new formula. -/
theorem gh_layer_flexible_graph (real : Baire_d J w R)
    (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X D) (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ) :
    ∃ B, M.mem B U ∧ M.MemberSubset B R ∧ WadgeStrict (D:=M) w R B E ∧
      GhNativeDecoderData (M:=M) w R f g x B ghLayerDecoder ∧
      Rt_truth_d B R (ghTraceReal ghLayerDecoder gh_layer_decoder_closed) (fun i => [x,f,g].get i) := by
  obtain ⟨_,_,_,_,_,_,bz,jt,_,⟨sT,ready⟩,root⟩ :=
    gh_layer_flexible_ready Z real idx dc ad xr hard frame sw st
  exact gh_layer_hard_graph Z real idx dc ad xr hard bz jt sT ready ghLayerDecoder gh_layer_decoder_closed root

#print axioms gh_layer_table_surjection
#print axioms gh_layer_hard_surjection
#print axioms gh_layer_hard_graph
#print axioms gh_layer_flexible_graph
end UltimateL.Intro.RankMarker
