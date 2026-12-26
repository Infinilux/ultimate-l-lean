import ColumnSourceFlat
import PrincipalActualADPlus
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.HODSeat.UBScaleSource UltimateL.RouteOrdGame
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

include Z W in
theorem capsule_image {H R x f g : N.Domain} (h : GhMarkedCapsule (M:=N) H R x f g) :
    GhMarkedCapsule (M:=M) (e.map H) (e.map R) (e.map x) (e.map f) (e.map g) := by
  let ρ : Env N 5 := ⟨fun j => [H,R,x,f,g].get j,fun _ => H⟩
  exact (ghMarkedCapsule_sat_l Z (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((delta0_image_l e.map e.inj e.full (gh_marked_capsule_bounded ..) ρ).mp
      ((ghMarkedCapsule_sat_l W ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr h))

include Z in
theorem flat_code_image {w R f g H B : N.Domain}
    (real : Baire_d I w R) (idx : Kc_index_d I w f g)
    (flat : FlatCapsuleCode (M:=N) w R f g H B) :
    FlatCapsuleCode (M:=M) (e.map w) (e.map R) (e.map f) (e.map g) (e.map H) (e.map B) := by
  obtain ⟨T,P,F,ht,wf,ed,bs,law⟩ := flat
  let ρ : Env N 4 := ⟨fun j => [R,P,T,F].get j,fun _ => H⟩
  have wf' : Wc_map_d (e.map R) (e.map P) (e.map T) (e.map F) :=
    (wc_map_sat_l Z.1 (image_env_l e.map ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((delta0_image_l e.map e.inj e.full (wc_map_delta_l ..) ρ).mp
      ((wc_map_sat_l W.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr wf))
  have en := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have up := idx.image_l W Z e.map e.inj e.full real.1
  refine ⟨e.map T,e.map P,e.map F,e.mem.mpr ht,wf',?_,(image_subset_iff_l e.map e.inj e.full).mpr bs,?_⟩
  · intro a b u v au bv
    obtain ⟨a',ar,rfl⟩ := (e.full R a).mp (wf'.function.bound_l au).1
    obtain ⟨b',br,rfl⟩ := (e.full R b).mp (wf'.function.bound_l bv).1
    obtain ⟨u',ut,rfl⟩ := (e.full T u).mp (wf'.function.bound_l au).2
    obtain ⟨v',vt,rfl⟩ := (e.full T v).mp (wf'.function.bound_l bv).2
    exact (en ..).symm.trans ((ed a' b' u' v' ((en ..).mpr au) ((en ..).mpr bv)).trans e.mem.symm)
  · intro a b ar br
    obtain ⟨a',ar',rfl⟩ := (e.full R a).mp ar
    obtain ⟨b',br',rfl⟩ := (e.full R b).mp br
    have af := fn0_of_function_l (ZF.modelsKP W) ((real.2 a').mp ar')
    have bf := fn0_of_function_l (ZF.modelsKP W) ((real.2 b').mp br')
    constructor
    · intro ab
      obtain ⟨c,p,cB⟩ := (law a' b' ar' br').mp ((en ..).mpr ab)
      exact ⟨e.map c,gh_code_pair_image W Z e p,e.mem.mpr cB⟩
    · rintro ⟨c,pc,cB⟩
      obtain ⟨u,uB,rfl⟩ := (e.full B c).mp cB
      obtain ⟨v,q⟩ := gh_codePair_exists W real.1 idx af bf
      have eq := pair_unique Z up ((rq_fn_image_l W Z e.map e.inj e.full ..).mp af)
        ((rq_fn_image_l W Z e.map e.inj e.full ..).mp bf) (gh_code_pair_image W Z e q) pc
      obtain rfl := e.inj eq
      exact (en ..).mp ((law a' b' ar' br').mpr ⟨v,q,uB⟩)

variable {V : Structure.{0}} (C : V.Models ZFC)
local_alias "ZV" => ZFC.models_zf_l C

/-- Under the actual trace, every original successful graph has a marked capsule with
a genuine one-sided tree in the common trace D. The result does NOT assert α<Θᴺ. -/
theorem actual_external_positive_capsule {w R Γ A S T : V.Domain}
    (count : ∃ f : Nat → V.Domain, Function.Surjective f) (pc : Wd_proper_d (pairs C))
    (real : Baire_d (pairs C) w R) (top : TopGamma (M:=V) w R Γ) (tr : Trace (M:=V) R Γ)
    (ag : V.mem A Γ) (s : Seed (M:=V) A R S) (big : Seed (M:=V) Γ R T) :
    let L := relativeModel ZV S
    let D := relativeModel ZV T
    let W₀ := la_model_zf_l S ZV s.transitive
    let Z₀ := la_model_zf_l T ZV big.transitive
    ∀ v θ x f g E : L.Domain, Baire_d (kp_pair_l (ZF.modelsKP W₀)) v (s.real ZV) →
      Kc_index_d (kp_pair_l (ZF.modelsKP W₀)) v f g → Theta (kp_pair_l (ZF.modelsKP W₀)) (s.real ZV) θ →
      L.MemberSubset E (s.real ZV) → GhFixedGoal (M:=L) x f g E (s.real ZV) →
      ∃ (e : FullMap L D) (H B : L.Domain) (α : D.Domain), (∀ y,(e.map y).val=y.val) ∧
        e.map (s.real ZV) = big.real ZV ∧ D.IsOrdinal α ∧
        GhMarkedCapsule (M:=D) (e.map H) (e.map (s.real ZV)) (e.map x) (e.map f) (e.map g) ∧
        FlatCapsuleCode (M:=L) v (s.real ZV) f g H B ∧
        PositiveCarrierAt Z₀ (e.map v) (e.map (s.real ZV)) (e.map f) (e.map g) (e.map H) α := by
  intro L D W₀ Z₀ v θ x f g E nr idx nt er pass
  obtain ⟨sub,ub⟩ := (top A).mp ag
  have adL := gh_trace_ad V C count pc ((satisfies_trace ZV).mpr ⟨w,R,Γ,real,top,tr⟩) real sub ub s
  have dcL := gh_relative_dc C real sub s v nr.1
  obtain ⟨H,B,mark,flat⟩ := named_full_capsule W₀ nr adL dcL idx nt er pass
  obtain ⟨_,e,ce,rr,cover⟩ := gh_trace_common_ad_scale_cover_l C count pc real top tr sub ub s big
  have br := flat.choose_spec.choose_spec.choose_spec.2.2.2.1
  obtain ⟨u,α,Q,F,U,ur,ord,prod,fs,tree,law⟩ := cover B br
  obtain rfl : u=e.map v := ur.1.eq_l Z₀.1 (image_omega_kp_l e.map e.inj e.full W₀ (ZF.modelsKP Z₀) nr.1)
  obtain ⟨K,P,F',hh,wf,ed,br',read⟩ := flat_code_image Z₀ W₀ e nr idx flat
  refine ⟨e,H,B,α,ce,rr,ord,capsule_image Z₀ W₀ e mark,flat,
    K,P,F',e.map B,hh,wf,ed,br',⟨Q,F,U,prod,fs,tree,fun y _=>law y⟩,read⟩
#print axioms actual_external_positive_capsule
end UltimateL.RouteCol
