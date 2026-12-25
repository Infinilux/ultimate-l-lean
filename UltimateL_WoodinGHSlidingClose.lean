import UltimateL_WoodinGHBoundedLayerReflection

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

set_predicate GhSlideLimitCore / ghSlideLimitCore_m (a) in M using K :=
  ⟪KP.ord0_sat_l(a) ∧ ∀ u ∈ a, ∃ v ∈ a, u ∈ v⟫

include Z in
set_option maxHeartbeats 1300000 in
/-- The intermediate limit needed for the previous-rank argument.
This does not appeal to an arbitrary closure-point theorem or to DC. -/
theorem gh_sliding_hard_intermediate_limit
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) :
    ∃ γ, M.mem γ ζ ∧ M.mem w γ ∧ M.IsLimitOrdinal γ := by
  have h' := hard
  obtain ⟨⟨_,_,_,_,seed,up,⟨su,ready⟩,_⟩,_⟩ := h'
  have tr := seed.transitive
  have tu := ja_transitive_l S P₀ tr up.2
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  have ws : M.MemberSubset w S := by
    intro n nw
    obtain ⟨a,_,q,hq,hqx⟩ := ((real.2 x).mp xr).2.2 n nw
    obtain ⟨u,uq,nu⟩ := (kpair_union_l M hq n).mpr (.inl rfl)
    exact tr u (tr q (tr x (tr R rs x xr) q hqx) u uq) n nu
  obtain ⟨lim,ht⟩ := gh_native_jensen_ready_height Z up tu su ready
  have wb := gh_native_ready_above_omega Z real seed up tu su ready
  have cross := limit_cross_values_of_native Z lim.1 tu su (fun i ib => ((ht i).mp ib).1) ready.2.1
  obtain ⟨h,hb,hh⟩ := gh_nested_height_ready Z tr lim up tu ht cross su wb
  obtain ⟨lh,wh⟩ := gh_nested_height_lim Z tr (real.1.isOrdinal K) hh
  let φ : Formula 1 1 := ghSlideLimitCore_m .newest
  have cl : φ.FreeClosed := ghSlideLimitCore_m_freeClosed _ rfl
  have delta : φ.IsDelta0 := .conj (KP.ord0_delta_l ..) (.forallMem _ (.existsMem _ (.mem ..)))
  obtain ⟨H,T,L,_,_,iso,fixed,small,_,params,transfer⟩ := gh_sliding_hard_local_reflection
    Z real idx xr hard φ cl delta [w,h] (by simp [((ht w).mp wb).1,((ht h).mp hb).1])
  have ww := fixed w (params w (by simp)) ws
  obtain ⟨γ,gt,hg⟩ := (iso.bijection_l K).1.1.2.2 h (params h (by simp))
  have wg := (iso.member _ _ _ _ ww hg).mp wh
  have read (a : M.Domain) :
      Formula.satisfies (ℳ:=M) ⟨fun _ => a,fun _ => S⟩ φ ↔
        M.IsOrdinal a ∧ ∀ i, M.mem i a → ∃ j, M.mem j a ∧ M.mem i j :=
    ghSlideLimitCore_sat_l Z _ .newest
  have val := (read γ).mp ((transfer (fun _ => h) (fun _ => γ) (fun _ => hg)).mp
      ((read h).mpr ⟨lh.1,lh.2.2⟩))
  exact ⟨γ,small γ gt val.1,wg,val.1,⟨w,wg⟩,val.2⟩

include Z in
theorem gh_sliding_hard_uncountable
    (real : Baire_d J w R) (idx : Kc_index_d J w f g) (xr : M.mem x R)
    (hard : GhSlidingHard Z w R I x f g E A S U β ζ) : M.mem w ζ := by
  obtain ⟨γ,gz,wg,_⟩ := gh_sliding_hard_intermediate_limit Z real idx xr hard
  obtain ⟨⟨_,_,_,_,_,lev,_⟩,zb,_⟩ := hard
  exact (lev.1.mem zb).transitive γ gz w wg

#print axioms gh_sliding_hard_intermediate_limit
#print axioms gh_sliding_hard_uncountable
end UltimateL.Intro.RankMarker
