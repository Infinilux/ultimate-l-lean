import UltimateL_WoodinGHNormShelfHull
import UltimateL_WoodinGHNormHullSeed
import UltimateL_WoodinGHNormSelectedIndex

/-! Actual internal real-surjective finite-fragment hulls of any transitive
carrier in the selected successor containing the original seed. This does
not assert that the carrier is a full lower Jensen level or that a native
rank-power history is upward absolute to such a level. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1600000

structure GhNormRealFragment (R S U A H G : M.Domain) (extra : List M.Domain)
    (Φ : Lr_family) : Prop where
  hull : M.mem H U
  graph : M.mem G U
  surjection : M.IsSetFunctionFromTo J G R H ∧ M.IsSetSurjectiveOnto J G R H
  inclusion : M.MemberSubset H A
  seed : M.MemberSubset S H
  center : M.mem S H
  keep : ∀ z∈extra,M.mem z H
  extensional : Mc_ext_d H
  queries : GhHullQueries inclusion ⟨⟨S,center⟩⟩ ⟨⟨S,inclusion S center⟩⟩ Φ

variable {w R f g S α V U A F : M.Domain}
include Z in
theorem gh_norm_native_fragment_hull (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (ts : M.TransitiveSet S) (stage : Ja_d S α V) (step : Jh_step_d V U) (nz : ∃ i, M.mem i α)
    (rs : M.mem R S) (su : M.mem S U) (αu : M.mem α U) (fu : M.mem F U)
    (fs : GhNormPartialNames (M:=M) R S F) (au : M.mem A U) (ta : M.TransitiveSet A)
    (sa : M.mem S A) (extra : List M.Domain) (params : ∀ x∈extra,M.mem x A) (Φ : Lr_family) :
    ∃ H G, GhNormRealFragment Z R S U A H G extra Φ := by
  have tv := ja_transitive_l S K₁ ts stage.2
  have rudV := gh_flat_closed_stage Z stage nz
  have rv := ja_seed_l S K₁ stage.2 R rs
  obtain ⟨_,sub,_⟩ := jh_step_spec_l K₁ step
  have tr := jh_step_transitive_l K₁ tv step
  obtain ⟨_,_,wv,_⟩ := gh_rud_closed_real_core Z real rudV rv
  have ru := sub R rv
  have wu := sub w wv
  have tail (i) (h : i∈S::extra) : M.mem i A := (List.mem_cons.mp h).elim
    (fun eq=>eq.symm ▸ sa) (params i)
  obtain ⟨X,L,xu,lu,nm,seed⟩ := gh_norm_finite_named_seed Z real idx tv step ru su fu fs (S::extra)
    (fun x h=>tr A au x (tail x h))
  have xa : M.MemberSubset X A := fun i h=>((seed i).mp h).elim (ta S sa i) (tail i)
  have sx : M.mem S X := (seed S).mpr (.inr List.mem_cons_self)
  have rx : M.MemberSubset R X := fun i ir=>(seed i).mpr (.inl (ts R rs i ir))
  obtain ⟨W,O,Q,C,wu',ou,qu,cu,_,order,pr,cover,single⟩ := gh_norm_native_ordinal_name_chart Z
    real idx ts stage step nz rs su αu fu fs
  obtain ⟨N,nu,covers,one⟩ := gh_norm_enclosure_chart Z real.1 tv rudV (tv w wv) wu step au qu pr cu cover single
  obtain ⟨e,empty,ew⟩ := real.1.1.1
  let Ψ : Lr_family := ⟨2,ghDiffQuery⟩::Φ
  obtain ⟨T,tu,stock⟩ := gh_norm_successor_query_shelf Z Ψ real.1 empty ew tv step wu ru au ta ⟨⟨S,sa⟩⟩
    wu' qu nu ou order one covers
  obtain ⟨H,G₀,hu,g₀u,gn,keep,hA,sH,all⟩ := gh_norm_shelf_real_hull Z real idx ew tv rudV
    (tv w wv) step wu ru au xu lu nm rx xa sx tu stock
  obtain ⟨G,gu,fn,onto⟩ := gh_norm_surjection_from_partial_names Z tv step ru hu g₀u gn sH
  refine ⟨H,G,hu,gu,⟨fn,onto⟩,hA,fun i h=>keep i ((seed i).mpr (.inl h)),sH,
    fun i h=>keep i ((seed i).mpr (.inr (List.mem_cons_of_mem _ h))),?_,?_⟩
  · apply gh_local_fragment_extensional Z hA ⟨⟨S,sH⟩⟩ ⟨⟨S,sa⟩⟩ ta
    intro q h
    have eq := List.mem_singleton.mp h
    exact all q (List.mem_cons.mpr (.inl eq))
  · intro q h
    exact all q (List.mem_cons_of_mem _ h)

variable {H G : M.Domain} {extra : List M.Domain} {Φ : Lr_family}
theorem GhNormRealFragment.truth (fr : GhNormRealFragment Z R S U A H G extra Φ) {n}
    (φ : Formula 1 n) (closed : φ.FreeClosed) (fragment : ∀ q∈ghPureQueries φ closed,q∈Φ)
    (ρ : Env (rt_model_l H ⟨⟨S,fr.center⟩⟩) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies
      (image_env_l (ghHullInc fr.inclusion ⟨⟨S,fr.center⟩⟩ ⟨⟨S,fr.inclusion S fr.center⟩⟩) ρ) φ :=
  gh_local_fragment_agreement fr.inclusion _ _ φ closed (fun q h=>fr.queries q (fragment q h)) ρ

attribute [local irreducible] ghNormExternalEval ghNormActualWindowRead
local_alias "ev" => ghNormExternalEval ghNormActualWindowRead
theorem gh_norm_selected_fragment_hull {b : Basis M} {x chart B P β t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (xr : M.mem x R)
    (sel : GhNormCanonicalFrame Z (b:=b) R (GhNormActualRaw Z ev b.w R b.T x f g) chart B P S β U t)
    (au : M.mem A U) (ta : M.TransitiveSet A) (sa : M.mem S A) (extra : List M.Domain)
    (params : ∀ y∈extra,M.mem y A) (Φ : Lr_family) :
    ∃ H G, GhNormRealFragment Z R S U A H G extra Φ := by
  obtain ⟨α,V,stage,succ,nz,αu,_⟩ := gh_norm_selected_index_unnameable Z bs dc idx xr sel
  have seed := sel.genuine.seed
  have upper := sel.genuine.level
  have tv := ja_transitive_l S K₁ seed.transitive stage.2
  have step := ja_successor_l S K₁ stage.1 succ stage.2 upper.2
  have su := jh_step_transitive_l K₁ tv step A au S sa
  have rs : M.mem R S := by
    obtain ⟨p,pair,tc⟩ := seed
    exact tc.1 p tc.2.1 R ((pair R).mpr (.inr rfl))
  obtain ⟨F,fu,fs⟩ := gh_norm_successor_signed_seed_names Z bs.reals idx bs.finite sel.genuine.generatorSubset
    sel.genuine.downset seed tv step su
  exact gh_norm_native_fragment_hull Z bs.reals idx seed.transitive stage step nz rs su αu fu fs au ta sa extra params Φ

#print axioms gh_norm_native_fragment_hull
#print axioms GhNormRealFragment.truth
#print axioms gh_norm_selected_fragment_hull
end UltimateL.Intro.RankMarker
