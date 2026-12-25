import UltimateL_WoodinGHBoundedLayerNarrow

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
include Z in
set_option maxHeartbeats 2600000 in
/-- No independent Jensen-height obstacle remains at regular δ.
If the fixed alternative still has no presented graph, the *actual*
compressed decoding layer already contains every SCS set of reals.
The equality case is distinguished from strict overshoot. -/
theorem gh_layer_narrow_alternative
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (dc : Dc_d J w) (ad : AD_d J)
    (xr : M.mem x R) (hard : GhSlidingHard Z w R I x f g E A S U β ζ)
    (frame : GhCutFrame Z U w q x α X D) (sw : M.SuccessorOf τ w) (st : M.SuccessorOf α τ)
    (th : Theta J R θ) (un : GhSCSUniverse Z w R f g V)
    (height : GhUnionHeight (M:=M) V δ) (card : M.IsCardinal J δ) (cf : M.IsCofinality J δ δ) :
    (∃ B, M.MemberSubset B R ∧ GhPresented Z w R θ B ∧ GhTwoSuslin Z w R B ∧
      GhNativeDecoderData (M:=M) w R f g x B ghLayerDecoder ∧
      Rt_truth_d B R (ghTraceReal ghLayerDecoder gh_layer_decoder_closed) (fun i => [x,f,g].get i)) ∨
    (∃ j L P η H q', M.mem j ζ ∧ M.mem η ζ ∧ M.mem q' η ∧ M.MemberSubset δ η ∧
      M.mem w j ∧ M.IsLimitOrdinal j ∧ Ja_d S j L ∧ M.mem R L ∧
      GhLayerIndex (M:=M) w R L P η H ∧ GhLayerLowDecode Z L w q' x ∧
      (∀ Y, GhTwoSuslin Z w R Y → M.mem Y L) ∧
      (M.mem δ η ↔ ∃ Y, M.mem Y L ∧ M.MemberSubset Y R ∧ ¬ GhTwoSuslin Z w R Y)) := by
  obtain ⟨j,L,P,η,H,q',jz,ez,qe,wj,lim,lev,rl,check,low,narrow⟩ :=
    gh_layer_narrow_compression Z real idx dc ad xr hard frame sw st
  obtain ⟨⟨_,_,_,ar,seed,_,_,_,_,_,_,_,_,_,Q,ν,W,rw,_⟩,_⟩ := hard
  have rank := gh_layer_index_sound Z real check
  by_cases ed : M.mem η δ
  · have wd := (height w).mpr ⟨gh_union_omega Z real idx ad dc th un,real.1.isOrdinal K⟩
    have jd := narrow δ wd (gh_union_limit_cardinal Z real idx ad dc th un height card) ed
    exact .inl (gh_layer_present_graph Z real idx ad dc th un height card lim wj lev rl check
      rw seed ar xr qe low cf jd ed)
  have sub : M.MemberSubset δ η := by
    rcases KP.ordinal_trichotomy_l K card.1 rank.2.1 with eq|lt|gt
    · exact fun _ h => eq ▸ h
    · exact rank.2.1.transitive _ lt
    · exact (ed gt).elim
  refine .inr ⟨j,L,P,η,H,q',jz,ez,qe,sub,wj,lim,lev,rl,check,low,?_,?_⟩
  · intro Y tree
    obtain ⟨i,_,yi⟩ := rw.2.2.1.2.1 Y ((rw.1 Y).mpr tree.1)
    exact (gh_layer_ambient_cut Z real ad lim wj seed.transitive lev rl check rw yi).mpr
      (sub i (gh_union_wadge_height Z real idx ad dc th un height rw yi
        (gh_martin_two_suslin Z real ad dc th tree).1))
  constructor
  · intro de
    obtain ⟨Y,yp,hd⟩ := rank.2.2.2.1 δ de
    obtain ⟨yl,yr⟩ := (rank.1 _).mp yp
    obtain ⟨i,_,yi⟩ := rw.2.2.1.2.1 Y ((rw.1 Y).mpr yr)
    have eq := gh_layer_ambient_rank Z real ad lim wj seed.transitive lev rl check rw yp de hd yi
    refine ⟨Y,yl,yr,fun tree => KP.mem_irrefl_d K δ ?_⟩
    have id' := gh_union_wadge_height Z real idx ad dc th un height rw yi
      (gh_martin_two_suslin Z real ad dc th tree).1
    exact eq.symm ▸ id'
  · rintro ⟨Y,yl,yr,notree⟩
    rcases KP.ordinal_trichotomy_l K card.1 rank.2.1 with eq|lt|gt
    · obtain ⟨i,_,yi⟩ := rw.2.2.1.2.1 Y ((rw.1 Y).mpr yr)
      have ie := (gh_layer_ambient_cut Z real ad lim wj seed.transitive lev rl check rw yi).mp yl
      exact (notree (gh_two_suslin_of_presented Z real ad dc th
        (gh_union_wadge_below Z real idx ad dc th un height rw yi (eq.symm ▸ ie)))).elim
    · exact lt
    · exact (ed gt).elim

#print axioms gh_layer_narrow_alternative
end UltimateL.Intro.RankMarker
