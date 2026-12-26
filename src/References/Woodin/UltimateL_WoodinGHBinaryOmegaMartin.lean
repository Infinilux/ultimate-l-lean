import UltimateL_WoodinGHBinaryOmegaAmalgamation
import UltimateL_WoodinGHPresentedLayerInSource
import UltimateL_WoodinGHPrefixBase
/-! One Martin-prefix witness containing the whole internally finite-depth
star closure, not one prefix for each bound on the depth. Source
decomposition and presentation of the original seed parameter remain
explicit; no Jensen-ready conclusion is asserted. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_option maxHeartbeats 1600000 in
theorem gh_actual_jensen_binary_pair_source {w R θ f g A S x : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (idx : Kc_index_d J w f g) (th : Theta J R θ)
    (ar : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (pre : GhPresented Z w R θ A)
    (all : ∀ y, La_d S y) (xr : M.mem x R) (od : Od_d x) :
    ∃ T U V E D, GhLayerProtection Z w R θ f g U V E D ∧
      M.mem S T ∧ M.MemberSubset R T ∧ GhBinaryPairClosure (M:=M) T U := by
  obtain ⟨β,γ,N,V,_,_,bg,gθ,lim,lo,hi,trN,trV,nv,⟨sn,_⟩,_,_⟩ :=
    gh_actual_clopen_jensen_names Z real idx th ar seed all xr od
  obtain ⟨G,gf,go⟩ := ja_below_theta_surjected_by_reals Z real th gθ ar seed hi
  have nt := ja_mem_l S (ZF.models_kpi_l Z) bg lo.2 hi.2
  obtain ⟨T,car,st,rt,tn⟩ := gh_actual_presented_seed_native_carrier Z real ad dc idx th ar seed pre
    trN trV sn nv nt gf go
  obtain ⟨U,exact',car'⟩ := gh_native_entire_binary_pair_closure Z real ad dc th idx car st
  have rud := plain_jensen_limit_rud Z lim lo
  have un : M.MemberSubset U N := exact'.2.2 N tn (fun x y xn yn z pair => by
    obtain ⟨p,pn,pr⟩ := rud.exists_l K .pair xn yn xn
    exact (Z.1.eq_of_same_members p z fun v => (pr v).trans (pair v).symm) ▸ pn)
  obtain ⟨E,D,prot⟩ := gh_protect_presented_layer_in_source Z real ad dc idx th car' trV
    (fun z zu => nv z (un z zu)) nt (fun nU => KP.mem_irrefl_d K N (un N nU)) gf go
  exact ⟨T,U,V,E,D,prot,st,rt,exact'⟩

theorem gh_presented_martin_entire_pair_slice {w R θ f g T U V E B S κ W : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ) (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)
    (parts : ∀ i, M.mem i κ → ∀ A', GhIndexCell (M := M) R W i A' → GhPresented Z w R θ A')
    (union : GhIndexUnion (M := M) R W κ E)
    (prot : GhLayerProtection Z w R θ f g U V E B)
    (st : M.mem S T) (rt : M.MemberSubset R T) (exact' : GhBinaryPairClosure (M:=M) T U) :
    ∃ Y Q C F, GhPresented Z w R θ Y ∧ Wc_map_d R Q C F ∧
      (∀ a b, Rd_entry_d a b Q ↔ M.mem a R ∧ M.mem b R ∧
        ∃ c, GhCodePair w f g a b c ∧ M.mem c Y) ∧
      M.MemberSubset U C ∧ M.mem S C ∧ M.MemberSubset R C ∧ GhLiteralAnchors (M:=M) w R f g F := by
  obtain ⟨_,D,H,X,I,u,_,_,chart,vote,_,_,Y₀,yi,sand⟩ :=
    gh_martin_vote_with_base Z real ad dc th ok small bad parts union prot.presented prot.included
  have large : GhSliceLarge (M:=M) I R H u (fun Y => M.MemberSubset B Y ∧ M.MemberSubset Y E) :=
    ⟨Y₀,yi,fun d Y dy sl => sand d dy Y sl⟩
  obtain ⟨space,_,_,cols⟩ := chart
  obtain ⟨⟨n,nw,xs⟩,maxI,_,_,map,_⟩ := vote
  obtain ⟨d,Y,dx,sl,by',ye⟩ := gh_slice_witness Z maxI large
  obtain ⟨Q,C,F,wc,read,cover,lit⟩ := prot.slices Y by' ye
  exact ⟨Y,Q,C,F,gh_presented_slice Z real ad dc th map (cols d (gh_words_inside Z space nw xs d dx)) sl,
    wc,read,cover,cover S (exact'.1 S st),fun r rr => cover r (exact'.1 r (rt r rr)),lit⟩
#print axioms gh_actual_jensen_binary_pair_source
#print axioms gh_presented_martin_entire_pair_slice
end UltimateL.Intro.RankMarker
