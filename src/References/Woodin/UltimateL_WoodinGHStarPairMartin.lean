import UltimateL_WoodinGHPresentedLayerInSource
import UltimateL_WoodinGHPrefixBase

/-! Keep the whole actual family `{S,x}` in one Martin slice by adding
its presented native graph as a single protected subrelation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhHasStarPairs (R S U : M.Domain) : Prop :=
  ∀ x, M.mem x R → ∃ p, M.mem p U ∧ Pair_d M p S x

set_option maxHeartbeats 2000000 in
theorem gh_actual_jensen_star_pair_source {w R θ f g A S x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ U V E D, GhLayerProtection Z w R θ f g U V E D ∧
      M.mem S U ∧ M.MemberSubset R U ∧ GhHasStarPairs (M := M) R S U := by
  obtain ⟨β,γ,T,V,_,_,bg,gθ,lim,lo,hi,trT,trV,tv,⟨st,_⟩,_,_⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  obtain ⟨G,gf,go⟩ := ja_below_theta_surjected_by_reals Z real th gθ ar seed hi
  have vt := ja_mem_l S (ZF.models_kpi_l Z) bg lo.2 hi.2
  obtain ⟨W,car,sw,rw,wt⟩ := gh_actual_presented_seed_native_carrier Z real ad dc idx th ar seed pre
    trT trV st tv vt gf go
  obtain ⟨U,car',shape⟩ := gh_native_star_pair_successor Z real ad dc th idx car sw
  have rud := plain_jensen_limit_rud Z lim lo
  have ut z (zu : M.mem z U) : M.mem z T := by
    rcases (shape z).mp zu with zw|⟨y,yw,pr⟩
    · exact wt z zw
    · obtain ⟨p,pt,pp⟩ := rud.exists_l K .pair st (wt y yw) st
      exact (Z.1.eq_of_same_members p z (fun y => (pp y).trans (pr y).symm)) ▸ pt
  obtain ⟨E,D,prot⟩ := gh_protect_presented_layer_in_source Z real ad dc idx th car' trV
    (fun z zu => tv z (ut z zu)) vt (fun tu => KP.mem_irrefl_d K T (ut T tu)) gf go
  refine ⟨U,V,E,D,prot,(shape S).mpr (.inl sw),fun y yr => (shape y).mpr (.inl (rw y yr)),?_⟩
  intro x xr
  obtain ⟨p,pr⟩ := KP.exists_pair K S x
  exact ⟨p,(shape p).mpr (.inr ⟨x,rw x xr,pr⟩),pr⟩

theorem gh_martin_vote_preserves_star_pairs {w R θ f g U V E B S κ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A', GhIndexCell (M := M) R W i A' → GhPresented Z w R θ A')
    (union : GhIndexUnion (M := M) R W κ E)
    (prot : GhLayerProtection Z w R θ f g U V E B)
    (su : M.mem S U) (ru : M.MemberSubset R U) (pairs : GhHasStarPairs (M := M) R S U) :
    ∃ D H X I u, GhPointwiseChart Z w R θ κ D H ∧
      GhActualVote (M := M) w R κ H E X I u ∧
      GhSliceLarge (M := M) I R H u (fun Y =>
        ∃ Q C F, Wc_map_d R Q C F ∧
          (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
            ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
          M.mem S C ∧ M.MemberSubset R C ∧
          GhLiteralAnchors (M := M) w R f g F ∧ GhHasStarPairs (M := M) R S C) := by
  obtain ⟨_,D,H,X,I,u,_,_,chart,vote,_,_,Y₀,yi,all⟩ :=
    gh_martin_vote_with_base Z real ad dc th ok small bad parts union prot.presented prot.included
  refine ⟨D,H,X,I,u,chart,vote,Y₀,yi,?_⟩
  intro d Y dy sl
  obtain ⟨Q,C,F,wc,read,cover,lit⟩ := prot.slices Y (all d dy Y sl).1 (all d dy Y sl).2
  refine ⟨Q,C,F,wc,read,cover S su,(fun x xr => cover x (ru x xr)),lit,?_⟩
  intro x xr
  obtain ⟨p,pu,pr⟩ := pairs x xr
  exact ⟨p,cover p pu,pr⟩

theorem gh_presented_martin_star_pair_slice {w R θ f g U V E B S κ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A', GhIndexCell (M := M) R W i A' → GhPresented Z w R θ A')
    (union : GhIndexUnion (M := M) R W κ E)
    (prot : GhLayerProtection Z w R θ f g U V E B)
    (su : M.mem S U) (ru : M.MemberSubset R U) (pairs : GhHasStarPairs (M := M) R S U) :
    ∃ Y Q C F, GhPresented Z w R θ Y ∧ Wc_map_d R Q C F ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      M.mem S C ∧ M.MemberSubset R C ∧
      GhLiteralAnchors (M := M) w R f g F ∧ GhHasStarPairs (M := M) R S C := by
  obtain ⟨D,H,X,I,u,chart,vote,large⟩ := gh_martin_vote_preserves_star_pairs Z real ad dc th
    ok small bad parts union prot su ru pairs
  obtain ⟨space,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,maxI,_,_,map,_⟩ := vote
  obtain ⟨d,Y,dx,sl,Q,C,F,rest⟩ := gh_slice_witness Z maxI large
  exact ⟨Y,Q,C,F,gh_presented_slice Z real ad dc th map (cols d (gh_words_inside Z space nw xs d dx)) sl,rest⟩

#print axioms gh_actual_jensen_star_pair_source
#print axioms gh_martin_vote_preserves_star_pairs
#print axioms gh_presented_martin_star_pair_slice
end UltimateL.Intro.RankMarker
