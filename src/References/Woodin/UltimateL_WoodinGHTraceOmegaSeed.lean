import UltimateL_WoodinGHTraceOmegaWords

/-! The actual transitive seed for the full pointclass. A seed over R
alone covers all the low transitive constituents of reals. Beyond it
one needs only individual sets of reals, the full pointclass as a
single parameter, and the unordered pair forming the original seed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Pmax
open UltimateL.Sealing LargeCardinal Internal UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (C : M.Models ZFC) (e : FullMap N M)
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R X Y B : N.Domain}

set_option maxHeartbeats 1400000 in
theorem gh_trace_seed_closed {Γ S : N.Domain} (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R))
    (trace : ∀ A, M.MemberSubset A (e.map R) →
      (UniversalBaire (M:=M) (e.map w) (e.map R) A ↔ ∃ a, e.map a = A))
    (pow : N.IsPowerSetOf Γ R) (seed : Seed (M:=N) Γ R S) : GhOmegaClosed e w S := by
  have hw := real.1
  have nat := gh_omega_closed_naturals W C e real upper
  have sets := gh_omega_closed_real_sets W C e real upper trace pow
  obtain ⟨U,small⟩ := seed_exists W R R
  obtain ⟨f,ff,onto⟩ := seed_surjected_by_reals W real (fun _ h => h) small
  have low := gh_omega_closed_surjection W C e (gh_omega_closed_reals W C e real upper) ff onto
  obtain ⟨q,pq,tq⟩ := small
  have ru := tq.1 q tq.2.1 R ((pq R).mpr (.inl rfl))
  have rg := (pow R).mpr (fun _ h => h)
  obtainₛ V,uv := ⟪U ∪ Γ⟫
  have mid := gh_omega_closed_union W C e hw nat low sets ⟨R,ru⟩ ⟨R,rg⟩
    (B:=V) (fun x xv => (uv x).mp xv)
  obtain ⟨p,pair,tc⟩ := seed
  obtainₛ A,sa := ⟪{Γ,Γ}⟫
  obtainₛ B,sb := ⟪{p,p}⟫
  have a b := (sa b).trans (Iff.of_eq (or_self _))
  have b x := (sb x).trans (Iff.of_eq (or_self _))
  obtainₛ Y,un := ⟪A ∪ B⟫
  have top := gh_omega_closed_union W C e hw nat (gh_omega_closed_single W e a)
    (gh_omega_closed_single W e b) ⟨Γ,(a Γ).mpr rfl⟩ ⟨p,(b p).mpr rfl⟩
    (B:=Y) (fun x xy => (un x).mp xy)
  have rv := (uv R).mpr (.inl ru)
  have py := (un p).mpr (.inr ((b p).mpr rfl))
  obtainₛ T,tt := ⟪V ∪ Y⟫
  have closed := gh_omega_closed_union W C e hw nat mid top ⟨R,rv⟩ ⟨p,py⟩
    (B:=T) (fun x xt => (tt x).mp xt)
  have tr : N.TransitiveSet T := by
    intro x xt y yx
    apply (tt y).mpr
    rcases (tt x).mp xt with xv|xy
    · apply Or.inl
      rcases (uv x).mp xv with xu|xg
      · exact (uv y).mpr (.inl (tq.1 x xu y yx))
      · exact (uv y).mpr (.inl (tq.1 R ru y ((pow x).mp xg y yx)))
    · rcases (un x).mp xy with xa|xb
      · obtain rfl := (a x).mp xa
        exact .inl ((uv y).mpr (.inr yx))
      · obtain rfl := (b x).mp xb
        rcases (pair y).mp yx with rfl|rfl
        · exact .inr ((un _).mpr (.inl ((a _).mpr rfl)))
        · exact .inl rv
  exact gh_omega_closed_sub W C e (tc.2.2 T tr ((tt p).mpr (.inr py))) closed

theorem gh_trace_seed_words_closed {Γ S L : N.Domain} (real : Baire_d I w R)
    (upper : Baire_d J (e.map w) (e.map R))
    (trace : ∀ A, M.MemberSubset A (e.map R) →
      (UniversalBaire (M:=M) (e.map w) (e.map R) A ↔ ∃ a, e.map a = A))
    (pow : N.IsPowerSetOf Γ R) (seed : Seed (M:=N) Γ R S)
    (space : Fseq_space_d I w S L) : GhOmegaClosed e w L := by
  have closed := gh_trace_seed_closed W C e real upper trace pow seed
  obtain ⟨p,_,tc⟩ := seed
  exact gh_omega_closed_words W C e real.1 (gh_omega_closed_naturals W C e real upper)
    closed ⟨p,tc.2.1⟩ space

#print axioms gh_trace_seed_closed
#print axioms gh_trace_seed_words_closed
end UltimateL.Intro.RankMarker
